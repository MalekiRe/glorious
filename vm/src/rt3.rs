//! The runtime of native code built from lowered Core (`Glorious/Native.lean`,
//! `docs/abi-3.md`): what the code calls for what it does not do itself.
//! Values are laid out by their types; the runtime reads one by the
//! description of its layout the code gives it, as the bytecode writes a
//! layout (`Reader::lay`), to show it as the machines do (`show`).

use super::*;
use std::sync::OnceLock;

/// What the program said when it started: its constructors' names, and what
/// each of its boxes holds.
struct Tables {
    names: Vec<String>,
    boxes: Vec<Laid>,
}

static TABLES: OnceLock<Tables> = OnceLock::new();

struct Io {
    input: VecDeque<i64>,
    out: BufWriter<io::Stdout>,
    line: String,
}

static IO: Mutex<Option<Io>> = Mutex::new(None);

fn with_io<T>(f: impl FnOnce(&mut Io) -> T) -> T {
    let mut io = IO.lock().expect("the runtime's output");
    f(io.as_mut().expect("the runtime started"))
}

fn tables() -> &'static Tables {
    TABLES.get().expect("the runtime started")
}

/// # Safety
/// `p` points at `n` readable bytes.
unsafe fn bytes<'a>(p: *const u8, n: i64) -> &'a [u8] {
    if n <= 0 {
        return &[];
    }
    // SAFETY: as the caller says.
    unsafe { std::slice::from_raw_parts(p, n as usize) }
}

/// Start the program: the tables read, its input taken from its arguments,
/// and `entry` run on a thread with room for deep recursion.
///
/// # Safety
/// The pointers are to the module's tables of the lengths given, and
/// `argv` to `argc` strings, as `main` is given them.
#[no_mangle]
pub unsafe extern "C" fn glo3_start(
    names: *const u8,
    names_len: i64,
    boxes: *const u8,
    boxes_len: i64,
    entry: extern "C" fn(),
    argc: i32,
    argv: *const *const std::ffi::c_char,
) -> i32 {
    // SAFETY: the module's own tables.
    let (names, boxes) = unsafe { (bytes(names, names_len), bytes(boxes, boxes_len)) };
    let mut r = Reader { bytes: names, pos: 0, lays: None };
    let names = r.list(Reader::string).expect("the program's names");
    let mut r = Reader { bytes: boxes, pos: 0, lays: None };
    let boxes = r.list(Reader::laid).expect("the program's boxes");
    let _ = TABLES.set(Tables { names, boxes });
    let args: Vec<String> = (1..argc.max(1))
        // SAFETY: `argv` has `argc` strings.
        .map(|i| unsafe { std::ffi::CStr::from_ptr(*argv.add(i as usize)) }.to_string_lossy().into_owned())
        .collect();
    let input = match inputs(&args) {
        Ok(input) => input,
        Err(e) => {
            eprintln!("{e}");
            return 64;
        }
    };
    *IO.lock().expect("the runtime's output") = Some(Io { input, out: BufWriter::new(io::stdout()), line: String::new() });
    let run = std::thread::Builder::new().stack_size(1 << 30).spawn(move || entry());
    match run.map(|t| t.join()) {
        Ok(Ok(())) => {
            with_io(|io| io.out.flush().expect("cannot write to standard output"));
            0
        }
        _ => 2,
    }
}

/// The program went wrong: what it wrote so far written, and it stops.
#[no_mangle]
pub extern "C" fn glo3_wrong() -> ! {
    with_io(|io| io.out.flush().expect("cannot write to standard output"));
    if std::env::var_os("GLORIOUS_RUN").is_none() {
        eprintln!("the program went wrong");
    }
    std::process::exit(2)
}

extern "C" {
    fn malloc(size: usize) -> *mut std::ffi::c_void;
    fn posix_memalign(at: *mut *mut std::ffi::c_void, align: usize, size: usize) -> i32;
    fn free(at: *mut std::ffi::c_void);
    fn realloc(at: *mut std::ffi::c_void, size: usize) -> *mut std::ffi::c_void;
    fn malloc_usable_size(at: *mut std::ffi::c_void) -> usize;
}

/// A block of `size` bytes at a multiple of `align`, from C's allocator:
/// `glo3_free` gives it back knowing only where it is.
#[no_mangle]
pub extern "C" fn glo3_alloc(size: i64, align: i64) -> *mut u8 {
    let size = size.max(1) as usize;
    let align = align.max(1) as usize;
    let p = if align <= 16 {
        // SAFETY: C's allocator, of a size that is not zero; its blocks are
        // at a multiple of 16.
        unsafe { malloc(size) }.cast::<u8>()
    } else {
        let mut p = std::ptr::null_mut();
        // SAFETY: `align` is a power of two at least a pointer's size.
        if unsafe { posix_memalign(&mut p, align, size) } != 0 {
            p = std::ptr::null_mut();
        }
        p.cast::<u8>()
    };
    if p.is_null() {
        std::alloc::handle_alloc_error(std::alloc::Layout::from_size_align(size, align).expect("a block"))
    }
    p
}

/// The value at `at` laid out as `l`, as the machines have it.
///
/// # Safety
/// `at` holds a value of the layout.
unsafe fn value_at(at: *const u8, l: &Lay) -> Value {
    match l {
        Lay::Int(n, signed) => {
            let mut raw = [0u8; 16];
            // SAFETY: the value has `n` bytes.
            unsafe { std::ptr::copy_nonoverlapping(at, raw.as_mut_ptr(), *n) };
            let mut v = u128::from_le_bytes(raw) as i128;
            let bits = 8 * *n as u32;
            if *signed && bits < 128 && (v >> (bits - 1)) & 1 == 1 {
                v -= 1i128 << bits;
            }
            Value::Int(v)
        }
        Lay::Fields(tag, fs) => {
            // SAFETY: each field is where the layout says.
            let fields = fs.iter().map(|(off, fl)| unsafe { value_at(at.add(*off), fl) }).collect();
            data(*tag, fields)
        }
        Lay::Tagged(cs) => {
            // SAFETY: the tag byte is first.
            let k = unsafe { *at } as usize;
            let (tag, fs) = &cs[k.min(cs.len() - 1)];
            // SAFETY: as for `Fields`.
            let fields = fs.iter().map(|(off, fl)| unsafe { value_at(at.add(*off), fl) }).collect();
            data(*tag, fields)
        }
        Lay::Boxed(i) => {
            // SAFETY: a box is the address of what it holds.
            let p = unsafe { std::ptr::read_unaligned(at as *const *const u8) };
            let inner = &tables().boxes[*i];
            // SAFETY: the box holds a value of its layout.
            unsafe { value_at(p, &inner.lay) }
        }
        // SAFETY: an address is 8 bytes.
        Lay::Addr => Value::Ref(unsafe { std::ptr::read_unaligned(at as *const usize) }, None),
        Lay::Callable => Value::Clo(Rc::new(Clo { func: usize::MAX, caps: Vec::new() })),
        Lay::Held | Lay::Nothing => unit(),
    }
}

/// The layout a description gives.
///
/// # Safety
/// `desc` is a description the module wrote (`Native.descOf`).
unsafe fn lay_of(desc: *const u8) -> Lay {
    // (Long enough for any layout the module writes; it is read only as far
    // as the layout goes.)
    // SAFETY: the description is the module's, read as far as it goes.
    let bytes = unsafe { std::slice::from_raw_parts(desc, 1 << 20) };
    let mut r = Reader { bytes, pos: 0, lays: None };
    r.lay().expect("a layout the program describes")
}

/// Host operation 0: the value written, on a line of its own.
///
/// # Safety
/// `at` holds a value of the layout `desc` describes.
#[no_mangle]
pub unsafe extern "C" fn glo3_write(at: *const u8, desc: *const u8) {
    // SAFETY: as the caller says.
    let v = unsafe { value_at(at, &lay_of(desc)) };
    let line = show(&tables().names, &v);
    with_io(|io| writeln!(io.out, "{line}").expect("cannot write to standard output"));
}

/// What `main` gave, shown as the VM shows it.
///
/// # Safety
/// As `glo3_write`.
#[no_mangle]
pub unsafe extern "C" fn glo3_result(at: *const u8, desc: *const u8) {
    // SAFETY: as the caller says.
    let v = unsafe { value_at(at, &lay_of(desc)) };
    let line = show(&tables().names, &v);
    if !(std::env::var_os("GLORIOUS_RUN").is_some() && line == "()") {
        with_io(|io| writeln!(io.out, "{line}").expect("cannot write to standard output"));
    }
}

/// Host operation 1: `(1, n)` with the next number of the input, or `(0, 0)`.
///
/// # Safety
/// `out` has room for two `i64`s.
#[no_mangle]
pub unsafe extern "C" fn glo3_read(out: *mut i64) {
    let (ok, n) = with_io(|io| match io.input.pop_front() {
        Some(n) => (1, n),
        None => (0, 0),
    });
    // SAFETY: as the caller says.
    unsafe {
        std::ptr::write_unaligned(out, ok);
        std::ptr::write_unaligned(out.add(1), n);
    }
}

/// Host operation 21: a character at the end of the line being written.
#[no_mangle]
pub extern "C" fn glo3_char(code: i64) {
    let c = u32::try_from(code).ok().and_then(char::from_u32).unwrap_or('\u{FFFD}');
    with_io(|io| io.line.push(c));
}

/// Host operation 22: the line being written, ended.
#[no_mangle]
pub extern "C" fn glo3_line() {
    with_io(|io| {
        let line = std::mem::take(&mut io.line);
        writeln!(io.out, "{line}").expect("cannot write to standard output");
    });
}

/// The floating-point operations the code leaves to the runtime, as the
/// machines work them out (`prim`): 0 to a whole number, 1 of a decimal, 2
/// digits, 3 their power of ten, 4 rounded.
#[no_mangle]
pub extern "C" fn glo3_float(op: i64, a: i128, b: i128) -> i128 {
    let p = match op {
        0 => Prim::FToInt,
        1 => Prim::FOfDecimal,
        2 => Prim::FDigits,
        3 => Prim::FExp10,
        _ => Prim::FRound,
    };
    match prim(p, &[Value::Int(a), Value::Int(b)]) {
        Ok(Value::Int(r)) => r,
        _ => glo3_wrong(),
    }
}

/// A block (`glo3_alloc`'s) as one of `size` bytes at a multiple of
/// `align`, what fits of it kept (`MemOp::Realloc`): C's `realloc`, which
/// may grow it where it is.
#[no_mangle]
pub extern "C" fn glo3_realloc(at: *mut u8, size: i64, align: i64) -> *mut u8 {
    let size = size.max(1) as usize;
    if align as usize <= 16 {
        // SAFETY: `at` is a block C's allocator made, given up here.
        let p = unsafe { realloc(at.cast(), size) }.cast::<u8>();
        if p.is_null() {
            std::alloc::handle_alloc_error(std::alloc::Layout::from_size_align(size, 16).expect("a block"))
        }
        return p;
    }
    let to = glo3_alloc(size as i64, align);
    // SAFETY: `at` is a live block of at least its usable size; `to` a new
    // one of `size`; the two do not overlap.
    unsafe {
        let old = malloc_usable_size(at.cast());
        std::ptr::copy_nonoverlapping(at, to, old.min(size));
    }
    glo3_free(at);
    to
}

/// A block given back (`MemOp::Free`, an operation's arguments once its arm
/// has them): to C's allocator, which made it (`glo3_alloc`).
#[no_mangle]
pub extern "C" fn glo3_free(at: *mut u8) {
    // SAFETY: `at` is null or a block `glo3_alloc` made, given back once.
    unsafe { free(at.cast()) }
}

// ---------------------------------------------------------------- unwinding

/// What is unwinding (`docs/abi-3.md` §6): the scope or handler it is going
/// to, and for a handler, the operation raised and its arguments.
#[derive(Clone, Copy)]
pub struct Unwinding {
    target: u64,
    op: u64,
    payload: *mut u8,
}

thread_local! {
    static UNWINDING: std::cell::Cell<Unwinding> =
        const { std::cell::Cell::new(Unwinding { target: 0, op: 0, payload: std::ptr::null_mut() }) };
    static SCOPES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A new scope's identity (a label's or a handler's); never 0.
#[no_mangle]
pub extern "C" fn glo3_scope() -> u64 {
    SCOPES.with(|s| {
        s.set(s.get() + 1);
        s.get()
    })
}

/// Unwinding to the scope `target`.
#[no_mangle]
pub extern "C" fn glo3_unwind_to(target: u64) {
    UNWINDING.with(|u| u.set(Unwinding { target, op: 0, payload: std::ptr::null_mut() }));
}

#[no_mangle]
pub extern "C" fn glo3_target() -> u64 {
    UNWINDING.with(|u| u.get().target)
}

#[no_mangle]
pub extern "C" fn glo3_op() -> u64 {
    UNWINDING.with(|u| u.get().op)
}

#[no_mangle]
pub extern "C" fn glo3_payload() -> *mut u8 {
    UNWINDING.with(|u| u.get().payload)
}

/// The unwinding reached its scope.
#[no_mangle]
pub extern "C" fn glo3_clear() {
    glo3_unwind_to(0);
}

/// What is unwinding, kept while a cleanup runs.
#[no_mangle]
pub extern "C" fn glo3_save() -> *mut Unwinding {
    Box::into_raw(Box::new(UNWINDING.with(std::cell::Cell::get)))
}

/// # Safety
/// `kept` is what `glo3_save` gave, given back once.
#[no_mangle]
pub unsafe extern "C" fn glo3_restore(kept: *mut Unwinding) {
    // SAFETY: as the caller says.
    let kept = unsafe { Box::from_raw(kept) };
    UNWINDING.with(|u| u.set(*kept));
}

/// A terminal operation raised with its arguments: unwinding, frame by
/// frame, to the nearest handler of it (target `u64::MAX`, the operation's
/// mark: each handler frame looks at the operation).
#[no_mangle]
pub extern "C" fn glo3_raise(op: u64, payload: *mut u8) {
    UNWINDING.with(|u| u.set(Unwinding { target: u64::MAX, op, payload }));
}

/// What was written so far, out: before C writes.
#[no_mangle]
pub extern "C" fn glo3_flush() {
    with_io(|io| io.out.flush().expect("cannot write to standard output"));
}
