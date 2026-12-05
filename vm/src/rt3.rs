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
    input: VecDeque<String>,
    out: BufWriter<io::Stdout>,
}

thread_local! {
    /// The line being written, by each thread: written out whole.
    static LINE: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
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
    *IO.lock().expect("the runtime's output") = Some(Io { input, out: BufWriter::new(io::stdout()) });
    on_overflow();
    let run = std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        note_stack();
        entry()
    });
    match run.map(|t| t.join()) {
        Ok(Ok(())) => {
            with_io(|io| io.out.flush().expect("cannot write to standard output"));
            0
        }
        _ => 2,
    }
}

/// The runtime made ready for a call C makes into the program, by the
/// bridge of an `extern "C" fn` (`Native.bridge`): in a library C linked
/// (`glorious native --lib`) nothing started it, so its tables, its output
/// and the handler of a stack run out of are made the first time; and a
/// thread of C's that has not called in before has its stack noted.
///
/// # Safety
/// The module's own tables, as `glo3_start` is given them.
#[no_mangle]
pub unsafe extern "C" fn glo3_enter(names: *const u8, names_len: i64, boxes: *const u8, boxes_len: i64) {
    if TABLES.get().is_none() {
        // SAFETY: the module's own tables.
        let (names, boxes) = unsafe { (bytes(names, names_len), bytes(boxes, boxes_len)) };
        let mut r = Reader { bytes: names, pos: 0, lays: None };
        let names = r.list(Reader::string).expect("the program's names");
        let mut r = Reader { bytes: boxes, pos: 0, lays: None };
        let boxes = r.list(Reader::laid).expect("the program's boxes");
        if TABLES.set(Tables { names, boxes }).is_ok() {
            let mut io = IO.lock().expect("the runtime's output");
            if io.is_none() {
                *io = Some(Io { input: VecDeque::new(), out: BufWriter::new(io::stdout()) });
            }
            drop(io);
            on_overflow();
        }
    }
    if THREAD_LOW.with(std::cell::Cell::get) == 0 {
        note_stack();
    }
}

/// An `extern "C" fn` unwound (an operation no handler took, a label): C
/// cannot be told, and there is nowhere to go on from.
#[no_mangle]
pub extern "C" fn glo3_export_unwound() -> ! {
    glo3_flush();
    eprintln!("the program went wrong in a function C called");
    std::process::exit(2)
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

// ---------------------------------------------------------------- the system
//
// What each system the runtime is built for (`glorious native --target`)
// has under its own names: C's allocator, memory for stacks and for code,
// and how a stack run out of is told (below).

#[cfg(unix)]
extern "C" {
    fn malloc(size: usize) -> *mut std::ffi::c_void;
    fn posix_memalign(at: *mut *mut std::ffi::c_void, align: usize, size: usize) -> i32;
    fn free(at: *mut std::ffi::c_void);
    fn realloc(at: *mut std::ffi::c_void, size: usize) -> *mut std::ffi::c_void;
    #[cfg_attr(target_vendor = "apple", link_name = "malloc_size")]
    fn malloc_usable_size(at: *const std::ffi::c_void) -> usize;
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
}

/// `mmap`'s flags for memory of the program's own (`MAP_PRIVATE |
/// MAP_ANONYMOUS`), and for memory not taken until it is touched
/// (`MAP_NORESERVE`).
#[cfg(target_os = "linux")]
const MAP_OWN: i32 = 0x02 | 0x20;
#[cfg(target_os = "linux")]
const MAP_NORESERVE: i32 = 0x4000;
#[cfg(target_vendor = "apple")]
const MAP_OWN: i32 = 0x02 | 0x1000;
#[cfg(target_vendor = "apple")]
const MAP_NORESERVE: i32 = 0x40;

/// A block at a multiple of `align` (more than 16), or none.
///
/// # Safety
/// `align` is a power of two.
#[cfg(unix)]
unsafe fn malloc_aligned(size: usize, align: usize) -> *mut u8 {
    let mut p = std::ptr::null_mut();
    // SAFETY: `align` is a power of two at least a pointer's size.
    if unsafe { posix_memalign(&mut p, align, size) } != 0 {
        return std::ptr::null_mut();
    }
    p.cast()
}

/// Whether a block is one `malloc_aligned` made that C's `realloc` cannot
/// take: here none, `free` and `realloc` take every block.
#[cfg(unix)]
fn aligned_block(_at: *mut u8) -> bool {
    false
}

/// How many bytes a live block of `glo3_alloc`'s has.
///
/// # Safety
/// `at` is such a block.
#[cfg(unix)]
unsafe fn usable_size(at: *mut u8) -> usize {
    // SAFETY: as the caller says.
    unsafe { malloc_usable_size(at.cast()) }
}

/// A block of `glo3_alloc`'s given back, or none.
///
/// # Safety
/// `at` is null or such a block, given back once.
#[cfg(unix)]
unsafe fn free_block(at: *mut u8) {
    // SAFETY: as the caller says.
    unsafe { free(at.cast()) }
}

#[cfg(windows)]
extern "C" {
    fn malloc(size: usize) -> *mut std::ffi::c_void;
    fn free(at: *mut std::ffi::c_void);
    fn realloc(at: *mut std::ffi::c_void, size: usize) -> *mut std::ffi::c_void;
    fn _msize(at: *mut std::ffi::c_void) -> usize;
    fn _aligned_malloc(size: usize, align: usize) -> *mut std::ffi::c_void;
    fn _aligned_free(at: *mut std::ffi::c_void);
    fn _aligned_msize(at: *mut std::ffi::c_void, align: usize, offset: usize) -> usize;
}

/// The blocks at a multiple of more than 16, by address, with that
/// alignment: Windows' C gives those back with `_aligned_free`, not `free`,
/// and `realloc` cannot take them. How many there are: with none, none is
/// looked for.
#[cfg(windows)]
static ALIGNED: Mutex<Option<std::collections::HashMap<usize, usize, std::hash::BuildHasherDefault<AddrHasher>>>> =
    Mutex::new(None);
#[cfg(windows)]
static ALIGNED_COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[cfg(windows)]
unsafe fn malloc_aligned(size: usize, align: usize) -> *mut u8 {
    // SAFETY: `align` is a power of two.
    let p = unsafe { _aligned_malloc(size, align) }.cast::<u8>();
    if !p.is_null() {
        ALIGNED.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_with(Default::default).insert(p as usize, align);
        ALIGNED_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    p
}

/// The alignment of a block `malloc_aligned` made, or none.
#[cfg(windows)]
fn aligned_of(at: *mut u8) -> Option<usize> {
    if ALIGNED_COUNT.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        return None;
    }
    ALIGNED.lock().unwrap_or_else(|e| e.into_inner()).as_ref().and_then(|m| m.get(&(at as usize)).copied())
}

#[cfg(windows)]
fn aligned_block(at: *mut u8) -> bool {
    aligned_of(at).is_some()
}

#[cfg(windows)]
unsafe fn usable_size(at: *mut u8) -> usize {
    // SAFETY: a live block, of the allocator that made it.
    unsafe {
        match aligned_of(at) {
            Some(align) => _aligned_msize(at.cast(), align, 0),
            None => _msize(at.cast()),
        }
    }
}

#[cfg(windows)]
unsafe fn free_block(at: *mut u8) {
    let aligned = ALIGNED_COUNT.load(std::sync::atomic::Ordering::Relaxed) != 0
        && ALIGNED.lock().unwrap_or_else(|e| e.into_inner()).as_mut().is_some_and(|m| m.remove(&(at as usize)).is_some());
    // SAFETY: null or a block given back once, to the allocator that made it.
    unsafe {
        if aligned {
            ALIGNED_COUNT.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
            _aligned_free(at.cast())
        } else {
            free(at.cast())
        }
    }
}

/// An address hashed by one multiply (`ALIGNED`): addresses need no defence
/// against collisions.
#[cfg(windows)]
#[derive(Default)]
struct AddrHasher(u64);
#[cfg(windows)]
impl std::hash::Hasher for AddrHasher {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes { self.0 = (self.0.rotate_left(8) ^ u64::from(b)).wrapping_mul(0x9E37_79B9_7F4A_7C15) }
    }
    fn write_usize(&mut self, n: usize) { self.0 = (n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(26) }
}

/// Where a closure's captures are (`Native.closure`): at a multiple of 16,
/// in a slot of a frame (of captures at a multiple of 8 at most); else 8
/// past a multiple of 16 (and of their alignment), as the word before them
/// says: 0 in a slot of a frame; 1 a fiber's, the captures of a resumption
/// (`glo3_fiber_new`); else in a block of the heap, that many bytes before
/// them.
const ENV_IN_FRAME: u64 = 0;
const ENV_OF_FIBER: u64 = 1;

/// The word before captures at `env`, or `ENV_IN_FRAME` where their address
/// says so (none's too).
///
/// # Safety
/// `env` is a callable's captures, or none.
unsafe fn env_word(env: *mut u8) -> u64 {
    if env as usize & 8 == 0 {
        return ENV_IN_FRAME;
    }
    // SAFETY: captures 8 past a multiple of 16 have the word before them.
    unsafe { env.sub(8).cast::<u64>().read() }
}

/// A block for a closure's captures that outlive its frame, `size` bytes 8
/// past a multiple of `align` and of 16 (`Native.capsOf`), the word before
/// them saying how far before them the block starts. (Placed in the block
/// by its address: an allocator may give a multiple of 8 only,
/// AddressSanitizer's does.)
#[no_mangle]
pub extern "C" fn glo3_env_alloc(size: i64, align: i64) -> *mut u8 {
    let a = align.max(16) as usize;
    let p = glo3_alloc((a - 1 + 8 + size.max(1) as usize) as i64, 8);
    let before = ((p as usize + a - 1) & !(a - 1)) + 8 - p as usize;
    // SAFETY: `before` (8 to `7 + a`) bytes into a block of `7 + a + size`,
    // the word before them in it.
    unsafe {
        let env = p.add(before);
        env.sub(8).cast::<u64>().write(before as u64);
        env
    }
}

/// A callable's captures given up: freed where they are a block of
/// `glo3_env_alloc`'s; whether they were.
#[no_mangle]
pub extern "C" fn glo3_env_release(env: *mut u8) -> bool {
    // SAFETY: a callable's captures, or none.
    let before = unsafe { env_word(env) };
    if before == ENV_IN_FRAME || before == ENV_OF_FIBER {
        return false;
    }
    // SAFETY: the block `glo3_env_alloc` made, `before` bytes before them.
    glo3_free(unsafe { env.sub(before as usize) });
    true
}

/// A callable given up (`Native.releaseEnv`): of a resumption, its fiber's
/// cleanups run (`glo3_cancel_callable`), whether it goes on unwinding;
/// else its captures freed where they are a block of the heap.
#[no_mangle]
pub extern "C" fn glo3_give_up(env: *mut u8) -> bool {
    // SAFETY: a callable's captures, or none.
    if unsafe { env_word(env) } == ENV_OF_FIBER {
        return glo3_cancel_callable(env);
    }
    glo3_env_release(env);
    false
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
        // SAFETY: `align` is a power of two at least a pointer's size.
        unsafe { malloc_aligned(size, align) }
    };
    if p.is_null() {
        std::alloc::handle_alloc_error(std::alloc::Layout::from_size_align(size, align).expect("a block"))
    }
    p
}

/// A block of `mem_alloc`'s: `glo3_alloc`'s, every byte of it zero, as the
/// machines' is, up to what C's allocator says it can hold
/// (`malloc_usable_size`), so that `glo3_realloc` finds past what it was
/// asked for only zeros.
#[no_mangle]
pub extern "C" fn glo3_alloc_zeroed(size: i64, align: i64) -> *mut u8 {
    let p = glo3_alloc(size, align);
    // SAFETY: a live block of C's allocator, of so many bytes it can hold.
    unsafe { std::ptr::write_bytes(p, 0, usable_size(p)) };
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
            // (Null: of several constructors, the first without fields,
            // which a box holds so, `Native.nullCtor`.)
            if p.is_null() {
                if let Lay::Tagged(cs) = &inner.lay {
                    if let Some((tag, _)) = cs.iter().find(|(_, fs)| fs.is_empty()) {
                        return data(*tag, Vec::new());
                    }
                }
            }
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

/// What `main` gave, shown as the VM shows it: nothing where it gives
/// nothing, `fn main() { .. }`, as `glorious run` shows it.
///
/// # Safety
/// As `glo3_write`.
#[no_mangle]
pub unsafe extern "C" fn glo3_result(at: *const u8, desc: *const u8) {
    // SAFETY: as the caller says.
    let v = unsafe { value_at(at, &lay_of(desc)) };
    let line = show(&tables().names, &v);
    if line != "()" {
        with_io(|io| writeln!(io.out, "{line}").expect("cannot write to standard output"));
    }
}

/// Host operation 1: `(1, n)` with the next number of the input, or `(0, 0)`.
///
/// # Safety
/// `out` has room for two `i64`s.
#[no_mangle]
pub unsafe extern "C" fn glo3_read(out: *mut i64) {
    let (ok, n) = with_io(|io| match crate::next_number(&mut io.input) {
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
    LINE.with(|l| l.borrow_mut().push(c));
}

/// Host operation 22: the line being written, ended.
#[no_mangle]
pub extern "C" fn glo3_line() {
    let line = LINE.with(|l| std::mem::take(&mut *l.borrow_mut()));
    with_io(|io| writeln!(io.out, "{line}").expect("cannot write to standard output"));
}

/// The floating-point operations the code leaves to the runtime, as the
/// machines work them out (`prim`): 0 to a whole number, 1 of a decimal, 2
/// digits, 3 their power of ten, 4 rounded. Its two operands are at `at`,
/// and what it gives is put in place of the first. (By address: C's
/// systems do not agree on how a 128-bit whole number is passed.)
///
/// # Safety
/// `at` has room for two `i128`s.
#[no_mangle]
pub unsafe extern "C" fn glo3_float(op: i64, at: *mut i128) {
    let p = match op {
        0 => Prim::FToInt,
        1 => Prim::FOfDecimal,
        2 => Prim::FDigits,
        3 => Prim::FExp10,
        _ => Prim::FRound,
    };
    // SAFETY: as the caller says.
    let (a, b) = unsafe { (std::ptr::read_unaligned(at), std::ptr::read_unaligned(at.add(1))) };
    match prim(p, &[Value::Int(a), Value::Int(b)]) {
        // SAFETY: as the caller says.
        Ok(Value::Int(r)) => unsafe { std::ptr::write_unaligned(at, r) },
        _ => glo3_wrong(),
    }
}

/// A block of `mem_alloc`'s (`glo3_alloc_zeroed`) as one of `size` bytes at
/// a multiple of `align`, what fits of it kept and the rest zero, as the
/// machines' (`MemOp::Realloc`): C's `realloc`, which may grow it where it
/// is. What it can hold past `size` is made zero too, which a later one
/// that grows it again keeps.
#[no_mangle]
pub extern "C" fn glo3_realloc(at: *mut u8, size: i64, align: i64) -> *mut u8 {
    let size = size.max(1) as usize;
    // SAFETY: `at` is a live block of this runtime's allocator.
    let old = unsafe { usable_size(at) };
    let p = if align as usize <= 16 && !aligned_block(at) {
        // SAFETY: `at` is a block C's allocator made, given up here.
        let p = unsafe { realloc(at.cast(), size) }.cast::<u8>();
        if p.is_null() {
            std::alloc::handle_alloc_error(std::alloc::Layout::from_size_align(size, 16).expect("a block"))
        }
        p
    } else {
        let to = glo3_alloc(size as i64, align);
        // SAFETY: `at` is a live block of `old` bytes; `to` a new one of
        // `size`; the two do not overlap.
        unsafe { std::ptr::copy_nonoverlapping(at, to, old.min(size)) };
        glo3_free(at);
        to
    };
    // (Past what was kept: zero. Before `old`, past what the block was
    // asked for, it was zero already.)
    let kept = old.min(size);
    // SAFETY: a live block of this runtime's allocator, of so many bytes it
    // can hold.
    unsafe {
        let room = usable_size(p);
        std::ptr::write_bytes(p.add(kept), 0, room - kept);
    }
    p
}

/// A block as one of `size` bytes at a multiple of `align`, what fits of it
/// kept, the rest as C's allocator leaves it (`MemOp::ReallocUnset`: a block
/// the program writes before it reads, a buffer the library fills).
#[no_mangle]
pub extern "C" fn glo3_realloc_unset(at: *mut u8, size: i64, align: i64) -> *mut u8 {
    let size = size.max(1) as usize;
    if align as usize <= 16 && !aligned_block(at) {
        // SAFETY: `at` is a block C's allocator made, given up here.
        let p = unsafe { realloc(at.cast(), size) }.cast::<u8>();
        if p.is_null() {
            std::alloc::handle_alloc_error(std::alloc::Layout::from_size_align(size, 16).expect("a block"))
        }
        return p;
    }
    // SAFETY: `at` is a live block of this runtime's allocator.
    let old = unsafe { usable_size(at) };
    let to = glo3_alloc(size as i64, align);
    // SAFETY: `at` is a live block of `old` bytes; `to` a new one of `size`;
    // the two do not overlap.
    unsafe { std::ptr::copy_nonoverlapping(at, to, old.min(size)) };
    glo3_free(at);
    to
}

/// A block given back (`MemOp::Free`, an operation's arguments once its arm
/// has them): to C's allocator, which made it (`glo3_alloc`).
#[no_mangle]
pub extern "C" fn glo3_free(at: *mut u8) {
    // SAFETY: `at` is null or a block `glo3_alloc` made, given back once.
    unsafe { free_block(at) }
}

// ---------------------------------------------------------------- unwinding

/// What is unwinding (`docs/abi-3.md` §6): the scope or handler it is going
/// to, and for a handler, the operation raised and its arguments. And
/// whether it leaves a computation an arm run in place did not resume
/// (`abandon`, the scope of the arm's handler, which it reaches first):
/// that computation is let go where it is, as a resumption no one resumes
/// or cancels is, and its cleanups do not run. Kept in the thread's block
/// of what runs (`Running`), where the code reads and writes it itself
/// (`Native.fiberCode`: unwinding to a scope, raising, and what is
/// unwinding read and cleared).
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Unwinding {
    target: u64,
    op: u64,
    payload: *mut u8,
    abandon: u64,
}

const NOT_UNWINDING: Unwinding = Unwinding { target: 0, op: 0, payload: std::ptr::null_mut(), abandon: 0 };

thread_local! {
    static SCOPES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn unwinding() -> *mut Unwinding {
    // SAFETY: the thread's block.
    unsafe { std::ptr::addr_of_mut!((*running()).unwinding) }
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
fn unwind_to(target: u64) {
    // SAFETY: the thread's block.
    unsafe { *unwinding() = Unwinding { target, ..NOT_UNWINDING } }
}

/// An arm run in place left without resuming, for what is unwinding: the
/// computation it interrupted is let go, up to its handler's scope; an
/// operation it raised goes there first, past the handlers between, which
/// are not around the arm.
#[no_mangle]
pub extern "C" fn glo3_arm_left(scope: u64) {
    // SAFETY: the thread's block.
    unsafe {
        let w = unwinding();
        if (*w).target == u64::MAX {
            (*w).target = scope;
        }
        (*w).abandon = scope;
    }
}

/// Unwinding out of the handler run in place of `scope`: what it let go
/// ends there, and an operation one of its arms raised is raised on from
/// there (whether it is one).
#[no_mangle]
pub extern "C" fn glo3_handler_left(scope: u64) -> bool {
    // SAFETY: the thread's block.
    unsafe {
        let w = unwinding();
        if (*w).abandon == scope {
            (*w).abandon = 0;
        }
        let raised = (*w).target == scope;
        if raised {
            (*w).target = u64::MAX;
        }
        raised
    }
}

/// Where it is unwinding to.
fn target() -> u64 {
    // SAFETY: the thread's block.
    unsafe { (*unwinding()).target }
}

/// The unwinding reached its scope.
fn clear() {
    unwind_to(0);
}

/// What is unwinding, kept while a cleanup runs.
#[no_mangle]
pub extern "C" fn glo3_save() -> *mut Unwinding {
    // SAFETY: the thread's block.
    Box::into_raw(Box::new(unsafe { *unwinding() }))
}

/// # Safety
/// `kept` is what `glo3_save` gave, given back once.
#[no_mangle]
pub unsafe extern "C" fn glo3_restore(kept: *mut Unwinding) {
    // SAFETY: as the caller says.
    let kept = unsafe { Box::from_raw(kept) };
    // SAFETY: the thread's block.
    unsafe { *unwinding() = *kept };
}

/// What `glo3_save` kept, given up: another unwinding took its place (a
/// cleanup left itself), and the arguments' block it had is freed.
///
/// # Safety
/// `kept` is what `glo3_save` gave, given back once.
#[no_mangle]
pub unsafe extern "C" fn glo3_discard(kept: *mut Unwinding) {
    // SAFETY: as the caller says.
    let kept = unsafe { Box::from_raw(kept) };
    if !kept.payload.is_null() {
        glo3_free(kept.payload);
    }
}

// ---------------------------------------------------------------- fibers

/// A handler's thunk on a stack of its own (`docs/abi-3.md` §5): where it
/// was left, and who switched to it; what it did last (`state`: 1 it gave
/// its value, 3 it unwound, 2 it performed `op` with `payload`, and waits
/// to be resumed with the block `resume` holds, none to be cancelled); the
/// handler's own block (`data`: its thunk, its captures, where its value
/// goes), and `body`, the code that runs the thunk there. And the handlers
/// run in place (`Direct`) installed on it, the innermost first, where it is
/// not running (`handlers`), and the operations its own handler serves
/// (`ops`, `nops` of them). The code reads and writes its fields itself, by
/// their offsets (`Native.fiberCode`).
#[repr(C)]
pub struct Fiber {
    magic: u64,
    sp: *mut u8,
    back: *mut u8,
    stack: *mut u8,
    body: extern "C" fn(*mut Fiber),
    data: *mut u8,
    state: u64,
    op: u64,
    payload: *mut u8,
    resume: *mut u8,
    parent: *mut Fiber,
    handlers: *mut Direct,
    ops: *const u64,
    nops: u64,
}

/// A handler whose arms each resume once, last (`Native.handled`): installed
/// in a slot of the frame that handles, it serves an operation by a call of
/// its arm where the operation is performed, with no fiber. The one
/// installed before it on the same stack (`prev`), its captures, its scope
/// (what an operation its arm raises unwinds to first, past the handlers
/// between), and `n` operations, each with its arm's code.
#[repr(C)]
pub struct Direct {
    prev: *mut Direct,
    n: u64,
    caps: *mut u8,
    scope: u64,
    arms: [(u64, *const u8); 0],
}

impl Direct {
    /// The code of the arm of `op`, where it serves it.
    ///
    /// # Safety
    /// `d` is an installed handler, its `n` arms after it.
    unsafe fn arm(d: *mut Direct, op: u64) -> *const u8 {
        // SAFETY: as the caller says.
        unsafe {
            let arms = std::ptr::addr_of!((*d).arms).cast::<(u64, *const u8)>();
            for i in 0..(*d).n as usize {
                let (o, code) = *arms.add(i);
                if o == op {
                    return code;
                }
            }
        }
        std::ptr::null()
    }
}

/// What runs on the thread, in a thread-local block of the module's
/// (`@glo3_handlers`), which the code reads and writes itself (it suspends
/// and runs fibers, and unwinds, in place: `Native.fiberCode`), given by
/// the function the module names first (`glo3_handlers_from`); else one of
/// the runtime's: the running stack's innermost handler run in place, the
/// running fiber (none: the thread's own stack), the innermost handler run
/// in place of the thread's own stack, kept there while a fiber runs, and
/// what is unwinding.
#[repr(C)]
pub struct Running {
    handlers: *mut Direct,
    current: *mut Fiber,
    root: *mut Direct,
    unwinding: Unwinding,
}

static HANDLERS_AT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

thread_local! {
    static OWN_RUNNING: std::cell::UnsafeCell<Running> = const {
        std::cell::UnsafeCell::new(Running {
            handlers: std::ptr::null_mut(),
            current: std::ptr::null_mut(),
            root: std::ptr::null_mut(),
            unwinding: NOT_UNWINDING,
        })
    };
}

/// The module's block of what runs, by the function that gives it for the
/// calling thread.
#[no_mangle]
pub extern "C" fn glo3_handlers_from(at: extern "C" fn() -> *mut Running) {
    HANDLERS_AT.store(at as usize, std::sync::atomic::Ordering::Relaxed);
}

fn running() -> *mut Running {
    let at = HANDLERS_AT.load(std::sync::atomic::Ordering::Relaxed);
    if at == 0 {
        return OWN_RUNNING.with(std::cell::UnsafeCell::get);
    }
    // SAFETY: what `glo3_handlers_from` was given.
    let at: extern "C" fn() -> *mut Running = unsafe { std::mem::transmute(at) };
    at()
}

fn handlers() -> *mut *mut Direct {
    // SAFETY: the thread's block.
    unsafe { std::ptr::addr_of_mut!((*running()).handlers) }
}

/// The running fiber; none, the thread's own stack.
fn current() -> *mut Fiber {
    // SAFETY: the thread's block.
    unsafe { (*running()).current }
}

fn set_current(f: *mut Fiber) {
    // SAFETY: the thread's block.
    unsafe { (*running()).current = f }
}

/// Where the innermost handler run in place of the stack of `f` (none: the
/// thread's own) is kept while that stack is not running.
fn kept_handlers(f: *mut Fiber) -> *mut *mut Direct {
    if f.is_null() {
        // SAFETY: the thread's block.
        unsafe { std::ptr::addr_of_mut!((*running()).root) }
    } else {
        // SAFETY: a live fiber.
        unsafe { std::ptr::addr_of_mut!((*f).handlers) }
    }
}

/// The nearest handler of `op` is one run in place, on a stack outside the
/// running one (the code looked on the running one itself): its arm is
/// called here, as if from that stack. What is running, and what is kept of
/// that stack, is saved in `save`, the code of the arm put after it; the
/// handler is given back. None: the nearest is a fiber's handler, or there
/// is none, and the operation is performed as one (`perform`).
///
/// # Safety
/// `save` is 5 words.
#[no_mangle]
pub unsafe extern "C" fn glo3_far(op: u64, save: *mut usize) -> *mut Direct {
    let h = handlers();
    let current = current();
    // SAFETY: the handlers on the running stacks are installed and alive,
    // and so is each fiber that runs another.
    unsafe {
        let mut list = *h;
        let mut f = current;
        loop {
            let mut d = list;
            while !d.is_null() {
                let code = Direct::arm(d, op);
                if !code.is_null() {
                    let kept = kept_handlers(f);
                    *save = current as usize;
                    *save.add(1) = *h as usize;
                    *save.add(2) = f as usize;
                    *save.add(3) = *kept as usize;
                    *save.add(4) = code as usize;
                    // (The arm runs where the handler was installed: what
                    // it performs is served outside it, by the stack the
                    // handler is on.)
                    set_current(f);
                    *h = (*d).prev;
                    return d;
                }
                d = (*d).prev;
            }
            if f.is_null() {
                return std::ptr::null_mut();
            }
            if (*f).nops > 0 && std::slice::from_raw_parts((*f).ops, (*f).nops as usize).contains(&op) {
                return std::ptr::null_mut();
            }
            f = (*f).parent;
            list = *kept_handlers(f);
        }
    }
}

/// After an arm `glo3_far` found: what was running runs again.
///
/// # Safety
/// `save` is what `glo3_far` saved.
#[no_mangle]
pub unsafe extern "C" fn glo3_far_back(save: *const usize) {
    // SAFETY: as the caller says.
    unsafe {
        *kept_handlers(*save.add(2) as *mut Fiber) = *save.add(3) as *mut Direct;
        *handlers() = *save.add(1) as *mut Direct;
        set_current(*save as *mut Fiber);
    }
}

/// What a fiber's first word is: a resumption is told from a closure by it
/// (`glo3_cancel_callable`).
const FIBER_MAGIC: u64 = 0x6669_6265_725f_676c;
/// How much a fiber's stack may grow to (reserved, not taken until used: a
/// page of it is memory once it is touched).
const FIBER_STACK: usize = 256 << 20;
/// What unwinds a cancelled fiber: its cleanups run, to its base.
const CANCEL_TARGET: u64 = u64::MAX - 1;

thread_local! {
    static STACKS: std::cell::RefCell<Vec<*mut u8>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Every fiber's stack made by the thread: the running stack is one of
    /// them, or the thread's own (not always the running fiber's: an arm run
    /// in place runs as its handler's stack, `glo3_far`).
    static MADE: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}

extern "C" {
    fn glo3_switch(save: *mut *mut u8, to: *mut u8);
    fn glo3_fiber_start();
}

// The switch: the stack pointer saved where `save` says, and `to` taken up,
// for each machine and its C (`first_frame` writes what a new fiber starts
// with). A Mach-O name is C's with `_` before it.
//
// On Linux and macOS, a stack that is not running has at its pointer where
// it goes on (on AArch64, then its frame pointer): the switch to it takes
// that off and jumps there, which is all the stacks agree on. So the code
// switches in place, saving only what it holds (`Native.fiberCode`), and
// what goes on there restores the rest of what it saved; this one saves
// and restores the registers C keeps. Jumping, not returning, leaves the
// machine's guess of where each return goes as it was on either stack.

// x86-64, as Linux and macOS call (System V): rbx, rbp, r12-r15. A new
// fiber starts with the fiber on its stack.
#[cfg(all(target_arch = "x86_64", unix))]
macro_rules! switch_sysv64 {
    ($p:literal) => {
        std::arch::global_asm!(
            concat!(".globl ", $p, "glo3_switch"),
            concat!($p, "glo3_switch:"),
            "push rbp", "push rbx", "push r12", "push r13", "push r14", "push r15",
            "lea rax, [rip + 2f]",
            "push rax",
            "mov [rdi], rsp",
            "mov rsp, rsi",
            "pop rax",
            "jmp rax",
            "2:",
            "pop r15", "pop r14", "pop r13", "pop r12", "pop rbx", "pop rbp",
            "ret",
            concat!(".globl ", $p, "glo3_fiber_start"),
            concat!($p, "glo3_fiber_start:"),
            "pop rdi",
            "call {main}",
            "ud2",
            main = sym glo3_fiber_main,
        );
    };
}
#[cfg(all(target_arch = "x86_64", unix, not(target_vendor = "apple")))]
switch_sysv64!("");
#[cfg(all(target_arch = "x86_64", target_vendor = "apple"))]
switch_sysv64!("_");

// AArch64 (AAPCS64, as Linux and macOS call): x19-x28, lr (x30) and
// d8-d15, 160 bytes below the stack pointer, then where it goes on and the
// frame pointer (x29). A new fiber starts with the fiber on its stack.
#[cfg(target_arch = "aarch64")]
macro_rules! switch_aapcs64 {
    ($p:literal) => {
        std::arch::global_asm!(
            ".p2align 2",
            concat!(".globl ", $p, "glo3_switch"),
            concat!($p, "glo3_switch:"),
            "sub sp, sp, #160",
            "stp x19, x20, [sp, #0]",
            "stp x21, x22, [sp, #16]",
            "stp x23, x24, [sp, #32]",
            "stp x25, x26, [sp, #48]",
            "stp x27, x28, [sp, #64]",
            "str x30, [sp, #80]",
            "stp d8, d9, [sp, #96]",
            "stp d10, d11, [sp, #112]",
            "stp d12, d13, [sp, #128]",
            "stp d14, d15, [sp, #144]",
            "adr x16, 2f",
            "stp x16, x29, [sp, #-16]!",
            "mov x16, sp",
            "str x16, [x0]",
            "mov sp, x1",
            "ldp x16, x29, [sp], #16",
            "br x16",
            "2:",
            "ldp x19, x20, [sp, #0]",
            "ldp x21, x22, [sp, #16]",
            "ldp x23, x24, [sp, #32]",
            "ldp x25, x26, [sp, #48]",
            "ldp x27, x28, [sp, #64]",
            "ldr x30, [sp, #80]",
            "ldp d8, d9, [sp, #96]",
            "ldp d10, d11, [sp, #112]",
            "ldp d12, d13, [sp, #128]",
            "ldp d14, d15, [sp, #144]",
            "add sp, sp, #160",
            "ret",
            ".p2align 2",
            concat!(".globl ", $p, "glo3_fiber_start"),
            concat!($p, "glo3_fiber_start:"),
            "ldr x0, [sp], #16",
            "bl {main}",
            "brk #0",
            main = sym glo3_fiber_main,
        );
    };
}
#[cfg(all(target_arch = "aarch64", not(target_vendor = "apple")))]
switch_aapcs64!("");
#[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
switch_aapcs64!("_");

// x86-64 Windows: rbx, rbp, rdi, rsi, r12-r15 and xmm6-xmm15, and the
// thread's stack as its information block (gs) says it is (its base,
// its limit, and where it was reserved), which the system grows a stack by
// and checks one against (`__chkstk`). A new fiber starts with `r12` the
// fiber. Then `glo3_called_back` (`glo3_callback`): the five whole numbers
// C gives a callback (rcx, rdx, r8, r9, then the stack) given to
// `called_back` after `r10`, its callback.
#[cfg(all(target_arch = "x86_64", windows))]
std::arch::global_asm!(
    ".globl glo3_switch",
    "glo3_switch:",
    "push rbp", "push rbx", "push rdi", "push rsi", "push r12", "push r13", "push r14", "push r15",
    "mov rax, qword ptr gs:[0x08]", "push rax",
    "mov rax, qword ptr gs:[0x10]", "push rax",
    "mov rax, qword ptr gs:[0x1478]", "push rax",
    "sub rsp, 160",
    "movaps xmmword ptr [rsp], xmm6",
    "movaps xmmword ptr [rsp + 16], xmm7",
    "movaps xmmword ptr [rsp + 32], xmm8",
    "movaps xmmword ptr [rsp + 48], xmm9",
    "movaps xmmword ptr [rsp + 64], xmm10",
    "movaps xmmword ptr [rsp + 80], xmm11",
    "movaps xmmword ptr [rsp + 96], xmm12",
    "movaps xmmword ptr [rsp + 112], xmm13",
    "movaps xmmword ptr [rsp + 128], xmm14",
    "movaps xmmword ptr [rsp + 144], xmm15",
    "mov qword ptr [rcx], rsp",
    "mov rsp, rdx",
    "movaps xmm6, xmmword ptr [rsp]",
    "movaps xmm7, xmmword ptr [rsp + 16]",
    "movaps xmm8, xmmword ptr [rsp + 32]",
    "movaps xmm9, xmmword ptr [rsp + 48]",
    "movaps xmm10, xmmword ptr [rsp + 64]",
    "movaps xmm11, xmmword ptr [rsp + 80]",
    "movaps xmm12, xmmword ptr [rsp + 96]",
    "movaps xmm13, xmmword ptr [rsp + 112]",
    "movaps xmm14, xmmword ptr [rsp + 128]",
    "movaps xmm15, xmmword ptr [rsp + 144]",
    "add rsp, 160",
    "pop rax", "mov qword ptr gs:[0x1478], rax",
    "pop rax", "mov qword ptr gs:[0x10], rax",
    "pop rax", "mov qword ptr gs:[0x08], rax",
    "pop r15", "pop r14", "pop r13", "pop r12", "pop rsi", "pop rdi", "pop rbx", "pop rbp",
    "ret",
    ".globl glo3_fiber_start",
    "glo3_fiber_start:",
    "mov rcx, r12",
    "sub rsp, 32",
    "call {main}",
    "ud2",
    ".globl glo3_called_back",
    "glo3_called_back:",
    "sub rsp, 56",
    "mov rax, qword ptr [rsp + 96]",
    "mov qword ptr [rsp + 40], rax",
    "mov qword ptr [rsp + 32], r9",
    "mov r9, r8",
    "mov r8, rdx",
    "mov rdx, rcx",
    "mov rcx, r10",
    "call {called_back}",
    "add rsp, 56",
    "ret",
    main = sym glo3_fiber_main,
    called_back = sym called_back,
);

/// Where a fiber begins: its body, which ends it (`glo3_fiber_finish`).
#[no_mangle]
pub extern "C" fn glo3_fiber_main(f: *mut Fiber) {
    // SAFETY: `f` is the fiber `glo3_fiber_new` made, running.
    unsafe { ((*f).body)(f) };
    glo3_wrong()
}

/// A new fiber's stack, `FIBER_STACK` bytes reserved: its lowest page kept
/// from use, the rest memory once it is touched.
#[cfg(unix)]
fn new_stack() -> *mut u8 {
    // SAFETY: a new private mapping, the lowest page kept from use.
    unsafe {
        let p = mmap(std::ptr::null_mut(), FIBER_STACK, 3, MAP_OWN | MAP_NORESERVE, -1, 0);
        if p as isize == -1 {
            glo3_wrong()
        }
        mprotect(p, 4096, 0);
        p
    }
}

/// How much of a fiber's stack on Windows is memory from the start: the
/// page below it is the stack's guard, which the system moves down, making
/// memory of each page touched, as far as the base of the reservation (the
/// fiber's stack as `glo3_switch` gives it to the thread's information
/// block). Running out, it raises a stack overflow (`overflowed`).
#[cfg(windows)]
const STACK_COMMIT: usize = 64 << 10;

#[cfg(windows)]
fn new_stack() -> *mut u8 {
    // SAFETY: a new reservation; memory made of its top, and a guard page
    // below that.
    unsafe {
        let p = VirtualAlloc(std::ptr::null_mut(), FIBER_STACK, MEM_RESERVE, PAGE_READWRITE);
        if p.is_null() {
            glo3_wrong()
        }
        let top = p.add(FIBER_STACK);
        if VirtualAlloc(top.sub(STACK_COMMIT), STACK_COMMIT, MEM_COMMIT, PAGE_READWRITE).is_null()
            || VirtualAlloc(top.sub(STACK_COMMIT + 4096), 4096, MEM_COMMIT, PAGE_READWRITE | PAGE_GUARD).is_null()
        {
            glo3_wrong()
        }
        p
    }
}

/// What a fiber's first switch to it takes up, written at the top of its
/// stack: where it then is. On Linux and macOS it goes on at
/// `glo3_fiber_start`, which takes the fiber off the stack, leaving it at a
/// multiple of 16, as a call wants it before it is made.
///
/// # Safety
/// `stack` is a fiber's stack (`new_stack`), not in use.
#[cfg(all(target_arch = "x86_64", unix))]
unsafe fn first_frame(stack: *mut u8, f: *mut Fiber) -> *mut u8 {
    // SAFETY: the top of the stack, written within it.
    unsafe {
        let top = stack.add(FIBER_STACK).cast::<u64>();
        let frame = top.sub(4);
        *frame.add(0) = glo3_fiber_start as *const () as usize as u64;
        *frame.add(1) = f as u64;
        *frame.add(2) = 0;
        *frame.add(3) = 0;
        frame.cast::<u8>()
    }
}

#[cfg(target_arch = "aarch64")]
unsafe fn first_frame(stack: *mut u8, f: *mut Fiber) -> *mut u8 {
    // SAFETY: the top of the stack, written within it.
    unsafe {
        let top = stack.add(FIBER_STACK).cast::<u64>();
        let frame = top.sub(4);
        *frame.add(0) = glo3_fiber_start as *const () as usize as u64;
        *frame.add(1) = 0; // x29
        *frame.add(2) = f as u64;
        *frame.add(3) = 0;
        frame.cast::<u8>()
    }
}

#[cfg(all(target_arch = "x86_64", windows))]
unsafe fn first_frame(stack: *mut u8, f: *mut Fiber) -> *mut u8 {
    // SAFETY: the top of the stack, written within it.
    unsafe {
        let top = stack.add(FIBER_STACK);
        let frame = top.cast::<u64>().sub(34);
        for i in 0..34 {
            *frame.add(i) = 0;
        }
        // (xmm6-xmm15 are the first 20 words.)
        *frame.add(20) = stack as u64; // where it was reserved
        *frame.add(21) = top.sub(STACK_COMMIT) as u64; // its limit
        *frame.add(22) = top as u64; // its base
        *frame.add(26) = f as u64; // r12
        *frame.add(31) = glo3_fiber_start as *const () as usize as u64;
        frame.cast::<u8>()
    }
}

/// A fiber 8 past a multiple of 16 with the word a callable's captures have
/// before them (`ENV_OF_FIBER`): a resumption's captures are its fiber.
/// (The block at 32, which Rust's allocator asks of C's for itself: a block
/// at 16 it takes from `malloc` as it is.)
#[repr(C, align(32))]
struct FiberBlock {
    word: u64,
    fiber: Fiber,
}

/// A fiber that will run `body` with the handler's block `data`, not
/// started; its handler serves the `nops` operations `ops`.
#[no_mangle]
pub extern "C" fn glo3_fiber_new(body: extern "C" fn(*mut Fiber), data: *mut u8, ops: *const u64, nops: u64) -> *mut Fiber {
    let stack = STACKS.with(|s| s.borrow_mut().pop()).unwrap_or_else(|| {
        let s = new_stack();
        MADE.with(|m| m.borrow_mut().push(s as usize));
        s
    });
    let b = Box::into_raw(Box::new(FiberBlock {
        word: ENV_OF_FIBER,
        fiber: Fiber {
            magic: FIBER_MAGIC,
            sp: std::ptr::null_mut(),
            back: std::ptr::null_mut(),
            stack,
            body,
            data,
            state: 0,
            op: 0,
            payload: std::ptr::null_mut(),
            resume: std::ptr::null_mut(),
            parent: std::ptr::null_mut(),
            handlers: std::ptr::null_mut(),
            ops,
            nops,
        },
    }));
    // SAFETY: a block just made.
    let f = unsafe { std::ptr::addr_of_mut!((*b).fiber) };
    // SAFETY: a stack of a fiber's, not in use.
    unsafe { (*f).sp = first_frame(stack, f) };
    f
}

/// Run a fiber, with `resume` the block it is resumed with (none the first
/// time, or to cancel it), until it gives its value, unwinds or performs:
/// which (`Fiber::state`).
/// (The handlers run in place of the stack that runs it are kept, and its
/// own taken up; given back as it stops.) The code does the same itself,
/// in place (`Native.fiberCode`).
fn fiber_run(f: *mut Fiber, resume: *mut u8) -> u64 {
    let h = handlers();
    // SAFETY: `f` is a live fiber, not running.
    unsafe {
        let parent = current();
        *kept_handlers(parent) = *h;
        *h = (*f).handlers;
        (*f).resume = resume;
        (*f).parent = parent;
        set_current(f);
        glo3_switch(&mut (*f).back, (*f).sp);
        set_current((*f).parent);
        *h = *kept_handlers((*f).parent);
        (*f).state
    }
}

/// The running fiber's thunk is done (`unwound`: by unwinding): back to
/// whoever ran it, for good.
#[no_mangle]
pub extern "C" fn glo3_fiber_finish(f: *mut Fiber, unwound: bool) {
    // SAFETY: `f` is the running fiber.
    unsafe {
        (*f).state = if unwound { 3 } else { 1 };
        let mut dead = std::ptr::null_mut();
        glo3_switch(&mut dead, (*f).back);
    }
    glo3_wrong()
}

/// A resumptive operation performed: the running fiber suspended for its
/// handler, and the block it is resumed with, or none if it is cancelled
/// (then it unwinds, running its cleanups). The code does the same itself,
/// in place (`Native.fiberCode`).
fn perform(op: u64, payload: *mut u8) -> *mut u8 {
    let f = current();
    if f.is_null() {
        glo3_wrong()
    }
    // SAFETY: `f` is the running fiber.
    unsafe {
        (*f).state = 2;
        (*f).op = op;
        (*f).payload = payload;
        (*f).handlers = *handlers();
        glo3_switch(&mut (*f).sp, (*f).back);
        let r = (*f).resume;
        if r.is_null() {
            unwind_to(CANCEL_TARGET);
        }
        r
    }
}

/// Unwinding from a resumption cancelled outside (`@drive`), or in place
/// (`Native.fiberCode`).
#[no_mangle]
pub extern "C" fn glo3_unwind_cancel() {
    unwind_to(CANCEL_TARGET);
}

/// A fiber that is done given back: its stack kept for the next.
#[no_mangle]
pub extern "C" fn glo3_fiber_free(f: *mut Fiber) {
    // SAFETY: `f` is a fiber that is done, freed once, in the block
    // `glo3_fiber_new` made.
    unsafe {
        let b = Box::from_raw(f.cast::<u8>().sub(std::mem::offset_of!(FiberBlock, fiber)).cast::<FiberBlock>());
        glo3_free(b.fiber.data);
        STACKS.with(|s| s.borrow_mut().push(b.fiber.stack));
    }
}

/// A resumption given up (`cancel`): its fiber resumed unwinding, each
/// cleanup in it run, then freed. A cleanup may leave for a label in the
/// fiber, which then goes on to its end: what it gives is let go of. One
/// that leaves it for a scope or handler outside goes on unwinding there:
/// whether it does. Of a callable that is not a resumption (the word before
/// its captures is not a fiber's), nothing.
#[no_mangle]
pub extern "C" fn glo3_cancel_callable(env: *mut u8) -> bool {
    // SAFETY: a callable's captures, or none.
    if unsafe { env_word(env) } != ENV_OF_FIBER {
        return false;
    }
    let f = env.cast::<Fiber>();
    // SAFETY: a fiber's captures are the fiber.
    debug_assert!(unsafe { (*f).magic } == FIBER_MAGIC);
    // (What it performs on the way, where a cleanup left for a label in it
    // and it went on, is performed on outside, and it is resumed with what
    // that gives.)
    let mut resume = std::ptr::null_mut();
    let unwinding = loop {
        match fiber_run(f, resume) {
            1 => break false,
            3 if target() == CANCEL_TARGET => {
                clear();
                break false;
            }
            3 => break true,
            // SAFETY: `f` performed and waits.
            _ => resume = unsafe { perform((*f).op, (*f).payload) },
        }
    };
    glo3_fiber_free(f);
    unwinding
}

/// What was written so far, out: before C writes.
#[no_mangle]
pub extern "C" fn glo3_flush() {
    with_io(|io| io.out.flush().expect("cannot write to standard output"));
}

/// Cells more than one holder reaches (host operations 6, 7, 8): the bytes
/// of what each holds, by number. Taking from an empty one waits while a
/// thread that may fill it runs, and goes wrong when none can (as the VM's
/// `Heap`).
struct Cells {
    cells: Vec<Option<Box<[u8]>>>,
    /// How many threads run the program, and the cell each one that waits
    /// waits for.
    threads: usize,
    waiting: Vec<usize>,
}

impl Cells {
    /// Whether every thread but the caller waits for a cell that is still
    /// empty: then none can fill one. (One whose cell has been filled is
    /// about to wake and go on.)
    fn stuck(&self) -> bool {
        let stuck = self.waiting.iter().filter(|&&at| self.cells.get(at).is_some_and(Option::is_none)).count();
        stuck + 1 >= self.threads
    }
}

static CELLS: Mutex<Cells> = Mutex::new(Cells { cells: Vec::new(), threads: 1, waiting: Vec::new() });
static FILLED: std::sync::Condvar = std::sync::Condvar::new();

/// ThreadSanitizer's `__tsan_acquire` and `__tsan_release`, where the
/// program was built with it (`GLORIOUS_SANITIZE=thread`).
type Annotate = unsafe extern "C" fn(*const u8);
static TSAN: std::sync::LazyLock<Option<(Annotate, Annotate)>> = std::sync::LazyLock::new(|| {
    // SAFETY: names ended by a zero; what they find has this type.
    unsafe {
        let acquire = dlsym(std::ptr::null_mut(), c"__tsan_acquire".as_ptr().cast());
        let release = dlsym(std::ptr::null_mut(), c"__tsan_release".as_ptr().cast());
        (!acquire.is_null() && !release.is_null()).then(|| {
            (std::mem::transmute::<*mut u8, Annotate>(acquire), std::mem::transmute::<*mut u8, Annotate>(release))
        })
    }
});

/// The sanitizer told that what holds the cells' lock now comes after
/// whatever let it go before (`acquire`), or the other way (`release`).
fn order_cells(release: bool) {
    if let Some((a, r)) = *TSAN {
        // SAFETY: the sanitizer's own functions, given an address.
        unsafe { (if release { r } else { a })(std::ptr::from_ref(&CELLS).cast()) };
    }
}

/// The sanitizer told that what the calling thread does from now comes
/// after whatever released `at` before (`acquire`), or that what it did
/// so far comes before whatever acquires it next (`release`): the pool's
/// hand-offs (`par`), which go through what it does not see.
pub(crate) fn tsan_sync(release: bool, at: *const u8) {
    if let Some((a, r)) = *TSAN {
        // SAFETY: the sanitizer's own functions, given an address.
        unsafe { (if release { r } else { a })(at) };
    }
}

/// The cells' lock, held. The sanitizer is told what it orders: this
/// runtime is not instrumented and Rust's `Mutex` is a futex it does not
/// see, so without this each value passed through a cell would look raced.
struct CellsHeld(Option<std::sync::MutexGuard<'static, Cells>>);

fn cells() -> CellsHeld {
    let held = CELLS.lock().unwrap_or_else(|e| e.into_inner());
    order_cells(false);
    CellsHeld(Some(held))
}

impl CellsHeld {
    /// Let go until a cell is put or a thread ends; then held again.
    fn wait(mut self) -> CellsHeld {
        let held = self.0.take().expect("the cells' lock held");
        order_cells(true);
        let held = FILLED.wait(held).unwrap_or_else(|e| e.into_inner());
        order_cells(false);
        CellsHeld(Some(held))
    }
}

impl Drop for CellsHeld {
    fn drop(&mut self) {
        if self.0.is_some() {
            order_cells(true);
        }
    }
}

impl std::ops::Deref for CellsHeld {
    type Target = Cells;
    fn deref(&self) -> &Cells {
        self.0.as_ref().expect("the cells' lock held")
    }
}

impl std::ops::DerefMut for CellsHeld {
    fn deref_mut(&mut self) -> &mut Cells {
        self.0.as_mut().expect("the cells' lock held")
    }
}

/// Host operation 6: a new cell holding the `size` bytes at `at`; its number.
///
/// # Safety
/// `at` holds `size` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn glo3_heap_new(at: *const u8, size: i64) -> i64 {
    // SAFETY: as the caller says.
    let held = unsafe { bytes(at, size) }.into();
    let mut c = cells();
    c.cells.push(Some(held));
    (c.cells.len() - 1) as i64
}

/// Host operation 7: what cell `at` holds, moved to `out` (`size` bytes); the
/// cell empty until it is put back.
///
/// # Safety
/// `out` has room for `size` bytes.
#[no_mangle]
pub unsafe extern "C" fn glo3_heap_take(at: i64, out: *mut u8, size: i64) {
    let mut c = cells();
    loop {
        let Some(slot) = usize::try_from(at).ok().and_then(|i| c.cells.get_mut(i)) else { glo3_wrong() };
        if let Some(held) = slot.take() {
            drop(c);
            FILLED.notify_all();
            let n = held.len().min(size.max(0) as usize);
            // SAFETY: as the caller says.
            unsafe { std::ptr::copy_nonoverlapping(held.as_ptr(), out, n) };
            return;
        }
        // (Empty: another thread may fill it, unless every other one waits
        // too.)
        if c.stuck() {
            drop(c);
            glo3_wrong()
        }
        let at = at as usize;
        c.waiting.push(at);
        c = c.wait();
        let me = c.waiting.iter().position(|&w| w == at).expect("counted as waiting");
        c.waiting.swap_remove(me);
    }
}

/// Host operation 8: cell `at` made to hold the `size` bytes at `from`.
///
/// # Safety
/// `from` holds `size` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn glo3_heap_put(at: i64, from: *const u8, size: i64) {
    // SAFETY: as the caller says.
    let held = unsafe { bytes(from, size) }.into();
    let mut c = cells();
    let Some(slot) = usize::try_from(at).ok().and_then(|i| c.cells.get_mut(i)) else { glo3_wrong() };
    *slot = Some(held);
    drop(c);
    FILLED.notify_all();
}

/// Host operation 10: a thread is to start that C is about to start: counted
/// from now, so that one waiting for what it will fill waits for it.
#[no_mangle]
pub extern "C" fn glo3_heap_coming() {
    cells().threads += 1;
}

/// What C calls when it calls a callable of the program's: the module's
/// adapter for the callable's arity (`Native`: `@glo3_adapt{n}`, which calls
/// the code with the captures and gives back what it gives, or -1 where it
/// unwound), the callable, and the thread that made it.
struct Callback {
    adapt: unsafe extern "C" fn(*const u8, *const u8, u64, u64, u64, u64, u64, *mut bool) -> u64,
    code: *const u8,
    env: *const u8,
    owner: std::thread::ThreadId,
}

/// Every callback made (`glo3_callback`): none is ever given up.
static CALLBACKS: Mutex<Vec<usize>> = Mutex::new(Vec::new());

/// # Safety
/// Called by the code `glo3_callback` writes.
unsafe extern "C" fn called_back(ctx: *const Callback, a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 {
    // SAFETY: the code is given the callback it was written for.
    let cb = unsafe { &*ctx };
    let mut unwound = false;
    // (A thread C started: its stack noted, as the program's first is.)
    if THREAD_LOW.with(std::cell::Cell::get) == 0 {
        note_stack();
    }
    // SAFETY: the adapter is the module's, for the callable's arity.
    let r = unsafe { (cb.adapt)(cb.code, cb.env, a, b, c, d, e, &mut unwound) };
    let other = std::thread::current().id() != cb.owner;
    if other {
        // (A thread C started: it ran, counted, from `glo3_heap_coming`.)
        glo3_flush();
        cells().threads -= 1;
        FILLED.notify_all();
    }
    if unwound {
        // C cannot be told: there is nowhere to go on from.
        glo3_flush();
        if other {
            eprintln!("the program went wrong in a thread C started");
        } else {
            eprintln!("the program went wrong in a function C called");
        }
        std::process::exit(2);
    }
    r
}

/// Host operation 5: the address of code C can call with up to five whole
/// numbers, which runs the callable (`code`, `env`) with them through
/// `adapt` and gives back the whole number it gives. Neither the code nor the
/// callable is ever let go of.
///
/// # Safety
/// `adapt` is the module's adapter for the callable's arity.
#[no_mangle]
pub unsafe extern "C" fn glo3_callback(
    adapt: unsafe extern "C" fn(*const u8, *const u8, u64, u64, u64, u64, u64, *mut bool) -> u64,
    code: *const u8,
    env: *const u8,
) -> u64 {
    let ctx = Box::into_raw(Box::new(Callback { adapt, code, env, owner: std::thread::current().id() }));
    // (Kept, with what it runs, for as long as the program: C may call it
    // at any time.)
    CALLBACKS.lock().unwrap_or_else(|e| e.into_inner()).push(ctx as usize);
    // SAFETY: code that calls `called_back` with `ctx`, as C calls it.
    unsafe { executable(&trampoline(ctx)) as u64 }
}

/// The code of a callback: the values C gives it moved over by one, the
/// first becoming `ctx`, and `called_back` jumped to. x86-64 (System V):
/// mov r9, r8; mov r8, rcx; mov rcx, rdx; mov rdx, rsi; mov rsi, rdi; mov
/// rdi, ctx; mov rax, called_back; jmp rax.
#[cfg(all(target_arch = "x86_64", unix))]
fn trampoline(ctx: *const Callback) -> Vec<u8> {
    let mut code: Vec<u8> = vec![
        0x4D, 0x89, 0xC1, 0x49, 0x89, 0xC8, 0x48, 0x89, 0xD1, 0x48, 0x89, 0xF2, 0x48, 0x89, 0xFE, 0x48, 0xBF,
    ];
    code.extend_from_slice(&(ctx as u64).to_le_bytes());
    code.extend_from_slice(&[0x48, 0xB8]);
    code.extend_from_slice(&(called_back as *const () as u64).to_le_bytes());
    code.extend_from_slice(&[0xFF, 0xE0]);
    code
}

#[cfg(all(target_arch = "x86_64", windows))]
extern "C" {
    fn glo3_called_back();
}

/// x86-64 Windows: one value more than C passes in registers, moved by
/// `glo3_called_back` (`glo3_switch`'s assembly), which takes `ctx` in
/// r10: mov r10, ctx; mov rax, glo3_called_back; jmp rax.
#[cfg(all(target_arch = "x86_64", windows))]
fn trampoline(ctx: *const Callback) -> Vec<u8> {
    let mut code: Vec<u8> = vec![0x49, 0xBA];
    code.extend_from_slice(&(ctx as u64).to_le_bytes());
    code.extend_from_slice(&[0x48, 0xB8]);
    code.extend_from_slice(&(glo3_called_back as *const () as u64).to_le_bytes());
    code.extend_from_slice(&[0xFF, 0xE0]);
    code
}

/// AArch64: mov x5, x4; mov x4, x3; mov x3, x2; mov x2, x1; mov x1, x0;
/// ldr x0, ctx; ldr x16, called_back; br x16; then the two words loaded.
#[cfg(target_arch = "aarch64")]
fn trampoline(ctx: *const Callback) -> Vec<u8> {
    let words: [u32; 8] = [0xAA04_03E5, 0xAA03_03E4, 0xAA02_03E3, 0xAA01_03E2, 0xAA00_03E1, 0x5800_0060, 0x5800_0090, 0xD61F_0200];
    let mut code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    code.extend_from_slice(&(ctx as u64).to_le_bytes());
    code.extend_from_slice(&(called_back as *const () as u64).to_le_bytes());
    code
}

/// A page of its own holding `code`, which may run and is no longer
/// written.
///
/// # Safety
/// `code` is machine code for this machine.
#[cfg(all(unix, not(all(target_vendor = "apple", target_arch = "aarch64"))))]
unsafe fn executable(code: &[u8]) -> *mut u8 {
    // SAFETY: a new private page, written, then made executable.
    unsafe {
        let page = mmap(std::ptr::null_mut(), 4096, 3, MAP_OWN, -1, 0);
        if page as isize == -1 {
            glo3_wrong()
        }
        std::ptr::copy_nonoverlapping(code.as_ptr(), page, code.len());
        if mprotect(page, 4096, 5) != 0 {
            glo3_wrong()
        }
        flush_icache(page, code.len());
        page
    }
}

// macOS on Apple silicon: a page is never writable and executable at once,
// and code that is not signed runs only from a page mapped for it
// (`MAP_JIT`), made writable for the thread writing it while it does.
#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
extern "C" {
    fn pthread_jit_write_protect_np(enabled: i32);
    fn sys_icache_invalidate(start: *mut std::ffi::c_void, len: usize);
}

#[cfg(all(target_vendor = "apple", target_arch = "aarch64"))]
unsafe fn executable(code: &[u8]) -> *mut u8 {
    const MAP_JIT: i32 = 0x0800;
    // SAFETY: a new page mapped for code, written by this thread.
    unsafe {
        let page = mmap(std::ptr::null_mut(), 16 << 10, 7, MAP_OWN | MAP_JIT, -1, 0);
        if page as isize == -1 {
            glo3_wrong()
        }
        pthread_jit_write_protect_np(0);
        std::ptr::copy_nonoverlapping(code.as_ptr(), page, code.len());
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(page.cast(), code.len());
        page
    }
}

#[cfg(windows)]
unsafe fn executable(code: &[u8]) -> *mut u8 {
    // SAFETY: a new page, written, then made executable.
    unsafe {
        let page = VirtualAlloc(std::ptr::null_mut(), 4096, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
        if page.is_null() {
            glo3_wrong()
        }
        std::ptr::copy_nonoverlapping(code.as_ptr(), page, code.len());
        let mut old = 0u32;
        if VirtualProtect(page, 4096, PAGE_EXECUTE_READ, &mut old) == 0 {
            glo3_wrong()
        }
        FlushInstructionCache(-1, page, code.len());
        page
    }
}

/// Code just written, made what the machine runs: on x86-64, nothing to do.
#[cfg(all(target_arch = "x86_64", unix))]
fn flush_icache(_at: *mut u8, _n: usize) {}

/// On AArch64, each line of it cleaned from the data cache, then let go of
/// from the instruction cache (as C's `__clear_cache`).
#[cfg(all(target_arch = "aarch64", not(target_vendor = "apple")))]
fn flush_icache(at: *mut u8, n: usize) {
    use std::arch::asm;
    let ctr: u64;
    // SAFETY: reading the cache type register, which user code may.
    unsafe { asm!("mrs {}, ctr_el0", out(reg) ctr) };
    let dline = 4usize << ((ctr >> 16) & 15);
    let iline = 4usize << (ctr & 15);
    let (start, end) = (at as usize, at as usize + n);
    // SAFETY: cache maintenance of memory of the program's own.
    unsafe {
        let mut a = start & !(dline - 1);
        while a < end {
            asm!("dc cvau, {}", in(reg) a);
            a += dline;
        }
        asm!("dsb ish");
        let mut a = start & !(iline - 1);
        while a < end {
            asm!("ic ivau, {}", in(reg) a);
            a += iline;
        }
        asm!("dsb ish", "isb");
    }
}

// A stack run out of: the page below it touched (a fiber's, `FIBER_STACK`;
// a thread's, below where its stack is) is told from any other fault, and
// the program stops as one that went wrong, saying why, what it wrote so
// far written. (On Linux and macOS the handler runs on a stack of its own,
// the thread's `sigaltstack`; on Windows on what the system keeps of the
// stack that ran out, `SetThreadStackGuarantee`.)

thread_local! {
    /// The lowest address of the running thread's own stack (not a fiber's).
    static THREAD_LOW: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Whether a fault at `at` is the running stack run out of.
fn stack_exhausted(at: usize) -> bool {
    let low = THREAD_LOW.with(std::cell::Cell::get);
    let page = 4096;
    (low != 0 && at + (1 << 20) >= low && at < low + 16 * page)
        || MADE.with(|m| m.try_borrow().is_ok_and(|m| m.iter().any(|&base| at >= base && at < base + 16 * page)))
}

/// The stack ran out: what was written so far written (where the output is
/// not held now), said, and the program stopped.
fn stack_exhausted_exit() -> ! {
    if let Ok(mut io) = IO.try_lock() {
        if let Some(io) = io.as_mut() {
            let _ = io.out.flush();
        }
    }
    let msg = b"the program went wrong: its stack is exhausted\n";
    // SAFETY: a write and an exit, as a signal handler may make them.
    #[cfg(unix)]
    unsafe {
        write(2, msg.as_ptr().cast(), msg.len());
        _exit(2)
    }
    // SAFETY: a write to standard error, and the process ended.
    #[cfg(windows)]
    unsafe {
        let mut n = 0u32;
        WriteFile(GetStdHandle(-12i32 as u32), msg.as_ptr(), msg.len() as u32, &mut n, std::ptr::null_mut());
        TerminateProcess(-1, 2);
        std::process::abort()
    }
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct SigAction {
    handler: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

#[cfg(target_os = "linux")]
impl SigAction {
    fn new(handler: usize, flags: i32) -> Self {
        SigAction { handler, mask: [0; 16], flags, restorer: 0 }
    }
}

#[cfg(target_vendor = "apple")]
#[repr(C)]
struct SigAction {
    handler: usize,
    mask: u32,
    flags: i32,
}

#[cfg(target_vendor = "apple")]
impl SigAction {
    fn new(handler: usize, flags: i32) -> Self {
        SigAction { handler, mask: 0, flags }
    }
}

#[cfg(target_os = "linux")]
#[repr(C)]
struct AltStack {
    sp: *mut u8,
    flags: i32,
    size: usize,
}

#[cfg(target_vendor = "apple")]
#[repr(C)]
struct AltStack {
    sp: *mut u8,
    size: usize,
    flags: i32,
}

/// The signals, `sigaction`'s flags (`SA_SIGINFO`, `SA_ONSTACK`), and where
/// `siginfo_t` has the address that faulted.
#[cfg(unix)]
const SIGSEGV: i32 = 11;
#[cfg(target_os = "linux")]
const SIGBUS: i32 = 7;
#[cfg(target_os = "linux")]
const SA_SIGINFO_ONSTACK: i32 = 4 | 0x0800_0000;
#[cfg(target_os = "linux")]
const SI_ADDR: usize = 16;
#[cfg(target_vendor = "apple")]
const SIGBUS: i32 = 10;
#[cfg(target_vendor = "apple")]
const SA_SIGINFO_ONSTACK: i32 = 0x40 | 0x1;
#[cfg(target_vendor = "apple")]
const SI_ADDR: usize = 24;

#[cfg(unix)]
extern "C" {
    fn sigaction(sig: i32, act: *const SigAction, old: *mut SigAction) -> i32;
    fn sigaltstack(ss: *const AltStack, old: *mut AltStack) -> i32;
    fn pthread_self() -> usize;
    fn write(fd: i32, buf: *const std::ffi::c_void, n: usize) -> isize;
    fn _exit(code: i32) -> !;
}

#[cfg(target_os = "linux")]
extern "C" {
    fn pthread_getattr_np(thread: usize, attr: *mut [u64; 8]) -> i32;
    fn pthread_attr_getstack(attr: *const [u64; 8], addr: *mut *mut u8, size: *mut usize) -> i32;
    fn pthread_attr_destroy(attr: *mut [u64; 8]) -> i32;
}

#[cfg(target_vendor = "apple")]
extern "C" {
    fn pthread_get_stackaddr_np(thread: usize) -> *mut u8;
    fn pthread_get_stacksize_np(thread: usize) -> usize;
}

/// The lowest address of the running thread's stack, where it is known.
#[cfg(target_os = "linux")]
fn thread_low() -> Option<usize> {
    // SAFETY: the C library's calls on this thread, each given what it fills.
    unsafe {
        let mut attr = [0u64; 8];
        if pthread_getattr_np(pthread_self(), &mut attr) != 0 {
            return None;
        }
        let mut addr = std::ptr::null_mut();
        let mut size = 0;
        let got = pthread_attr_getstack(&attr, &mut addr, &mut size) == 0;
        pthread_attr_destroy(&mut attr);
        got.then_some(addr as usize)
    }
}

#[cfg(target_vendor = "apple")]
fn thread_low() -> Option<usize> {
    // SAFETY: the C library's calls on this thread. (`stackaddr` is its top.)
    unsafe {
        let t = pthread_self();
        let top = pthread_get_stackaddr_np(t) as usize;
        (top != 0).then(|| top - pthread_get_stacksize_np(t))
    }
}

/// The handler of the faults a stack run out of makes, for every thread.
#[cfg(unix)]
fn on_overflow() {
    let act = SigAction::new(overflowed as *const () as usize, SA_SIGINFO_ONSTACK);
    // SAFETY: a handler as the C library's `sigaction` takes it.
    unsafe {
        sigaction(SIGSEGV, &act, std::ptr::null_mut());
        sigaction(SIGBUS, &act, std::ptr::null_mut());
    }
}

/// The running thread's stack noted, and a stack for the handler.
#[cfg(unix)]
pub(crate) fn note_stack() {
    if let Some(low) = thread_low() {
        THREAD_LOW.with(|l| l.set(low));
    }
    const ALT: usize = 64 << 10;
    // SAFETY: a new private mapping, given to this thread's handler.
    unsafe {
        let sp = mmap(std::ptr::null_mut(), ALT, 3, MAP_OWN, -1, 0);
        if sp as isize != -1 {
            sigaltstack(&AltStack { sp, flags: 0, size: ALT }, std::ptr::null_mut());
        }
    }
}

/// # Safety
/// Called by the system for SIGSEGV or SIGBUS, with what faulted.
#[cfg(unix)]
unsafe extern "C" fn overflowed(sig: i32, info: *const u8, _ctx: *mut u8) {
    // (The address that faulted, `si_addr`.)
    // SAFETY: the system's `siginfo_t` for this fault.
    let at = unsafe { *(info.add(SI_ADDR) as *const usize) };
    if !stack_exhausted(at) {
        // (Any other fault: as it would have been.)
        let act = SigAction::new(0, 0);
        // SAFETY: the default action back; the fault happens again.
        unsafe { sigaction(sig, &act, std::ptr::null_mut()) };
        return;
    }
    stack_exhausted_exit()
}

#[cfg(windows)]
#[link(name = "kernel32")]
extern "system" {
    fn VirtualAlloc(at: *mut u8, size: usize, kind: u32, protect: u32) -> *mut u8;
    fn VirtualProtect(at: *mut u8, size: usize, protect: u32, old: *mut u32) -> i32;
    fn FlushInstructionCache(process: isize, at: *const u8, size: usize) -> i32;
    fn AddVectoredExceptionHandler(first: u32, handler: unsafe extern "system" fn(*const *const u8) -> i32) -> *mut u8;
    fn SetThreadStackGuarantee(size: *mut u32) -> i32;
    fn GetCurrentThreadStackLimits(low: *mut usize, high: *mut usize);
    fn GetStdHandle(which: u32) -> isize;
    fn WriteFile(file: isize, buf: *const u8, n: u32, written: *mut u32, overlapped: *mut u8) -> i32;
    fn TerminateProcess(process: isize, code: u32) -> i32;
}

#[cfg(windows)]
const MEM_COMMIT: u32 = 0x1000;
#[cfg(windows)]
const MEM_RESERVE: u32 = 0x2000;
#[cfg(windows)]
const PAGE_READWRITE: u32 = 0x04;
#[cfg(windows)]
const PAGE_EXECUTE_READ: u32 = 0x20;
#[cfg(windows)]
const PAGE_GUARD: u32 = 0x100;

#[cfg(windows)]
fn on_overflow() {
    // SAFETY: a handler as the system takes it, called first.
    unsafe { AddVectoredExceptionHandler(1, overflowed) };
}

/// The running thread's stack noted, and room kept on it for the handler.
#[cfg(windows)]
pub(crate) fn note_stack() {
    // SAFETY: the system's calls on this thread, each given what it fills.
    unsafe {
        let (mut low, mut high) = (0, 0);
        GetCurrentThreadStackLimits(&mut low, &mut high);
        THREAD_LOW.with(|l| l.set(low));
        let mut keep: u32 = 64 << 10;
        SetThreadStackGuarantee(&mut keep);
    }
}

/// A stack overflow (`STATUS_STACK_OVERFLOW`), or an access below a fiber's
/// stack (`STATUS_ACCESS_VIOLATION`, the address its second parameter):
/// the program stopped. Any other exception is left to whoever handles it.
///
/// # Safety
/// Called by the system with an `EXCEPTION_POINTERS`, its record first.
#[cfg(windows)]
unsafe extern "system" fn overflowed(info: *const *const u8) -> i32 {
    // SAFETY: the system's record of the exception.
    let exhausted = unsafe {
        let rec = *info;
        let code = *(rec as *const u32);
        code == 0xC000_00FD || (code == 0xC000_0005 && stack_exhausted(*(rec.add(40) as *const usize)))
    };
    if !exhausted {
        // (EXCEPTION_CONTINUE_SEARCH.)
        return 0;
    }
    stack_exhausted_exit()
}
