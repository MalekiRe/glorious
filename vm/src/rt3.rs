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

/// The blocks that hold the captures of closures that outlive the frame that
/// made them (`glo3_env_alloc`), by address: a callable given up frees its
/// captures where they are one of these, and not where they are in a frame.
static ENVS: Mutex<Option<std::collections::HashSet<usize, std::hash::BuildHasherDefault<AddrHasher>>>> = Mutex::new(None);

/// An address hashed by one multiply: the registry is asked of each
/// callable given up, and addresses need no defence against collisions.
#[derive(Default)]
struct AddrHasher(u64);
impl std::hash::Hasher for AddrHasher {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes { self.0 = (self.0.rotate_left(8) ^ u64::from(b)).wrapping_mul(0x9E37_79B9_7F4A_7C15) }
    }
    fn write_usize(&mut self, n: usize) { self.0 = (n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(26) }
}
/// How many there are: none, and a callable given up is not looked for.
#[no_mangle]
pub static glo3_env_count: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A block for a closure's captures that outlive its frame, noted so.
#[no_mangle]
pub extern "C" fn glo3_env_alloc(size: i64, align: i64) -> *mut u8 {
    let p = glo3_alloc(size, align);
    ENVS.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_with(Default::default).insert(p as usize);
    glo3_env_count.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    p
}

/// A callable's captures given up: freed where they are a block of
/// `glo3_env_alloc`'s; whether they were.
#[no_mangle]
pub extern "C" fn glo3_env_release(env: *mut u8) -> bool {
    if env.is_null() || glo3_env_count.load(std::sync::atomic::Ordering::Relaxed) == 0 {
        return false;
    }
    let mine = ENVS.lock().unwrap_or_else(|e| e.into_inner()).as_mut().is_some_and(|s| s.remove(&(env as usize)));
    if mine {
        glo3_env_count.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
        // SAFETY: a block of `glo3_alloc`'s, given up once: it is no longer noted.
        unsafe { free(env.cast()) };
    }
    mine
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

/// A terminal operation raised with its arguments: unwinding, frame by
/// frame, to the nearest handler of it (target `u64::MAX`, the operation's
/// mark: each handler frame looks at the operation).
#[no_mangle]
pub extern "C" fn glo3_raise(op: u64, payload: *mut u8) {
    UNWINDING.with(|u| u.set(Unwinding { target: u64::MAX, op, payload }));
}

// ---------------------------------------------------------------- fibers

/// A handler's thunk on a stack of its own (`docs/abi-3.md` §5): where it
/// was left, and who switched to it; what it did last (`state`: 1 it gave
/// its value, 3 it unwound, 2 it performed `op` with `payload`, and waits
/// to be resumed with the block `resume` holds, none to be cancelled); the
/// handler's own block (`data`: its thunk, its captures, where its value
/// goes), and `body`, the code that runs the thunk there.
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
    static CURRENT: std::cell::Cell<*mut Fiber> = const { std::cell::Cell::new(std::ptr::null_mut()) };
    static STACKS: std::cell::RefCell<Vec<*mut u8>> = const { std::cell::RefCell::new(Vec::new()) };
}

extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(addr: *mut u8, len: usize, prot: i32) -> i32;
    fn glo3_switch(save: *mut *mut u8, to: *mut u8);
}

// The switch: the callee-saved registers and the stack pointer saved where
// `save` says, those of `to` taken up. A new fiber's stack holds the
// registers it starts with (`r12` the fiber) and `glo3_fiber_start` to
// return to.
std::arch::global_asm!(
    ".globl glo3_switch",
    "glo3_switch:",
    "push rbp", "push rbx", "push r12", "push r13", "push r14", "push r15",
    "mov [rdi], rsp",
    "mov rsp, rsi",
    "pop r15", "pop r14", "pop r13", "pop r12", "pop rbx", "pop rbp",
    "ret",
    ".globl glo3_fiber_start",
    "glo3_fiber_start:",
    "mov rdi, r12",
    "call glo3_fiber_main",
    "ud2",
);

extern "C" {
    fn glo3_fiber_start();
}

/// Where a fiber begins: its body, which ends it (`glo3_fiber_finish`).
#[no_mangle]
pub extern "C" fn glo3_fiber_main(f: *mut Fiber) {
    // SAFETY: `f` is the fiber `glo3_fiber_new` made, running.
    unsafe { ((*f).body)(f) };
    glo3_wrong()
}

/// A fiber that will run `body` with the handler's block `data`, not
/// started.
#[no_mangle]
pub extern "C" fn glo3_fiber_new(body: extern "C" fn(*mut Fiber), data: *mut u8) -> *mut Fiber {
    let stack = STACKS.with(|s| s.borrow_mut().pop()).unwrap_or_else(|| {
        // SAFETY: a new private mapping, the lowest page kept from use.
        unsafe {
            let p = mmap(std::ptr::null_mut(), FIBER_STACK, 3, 0x22 | 0x4000, -1, 0);
            if p as isize == -1 {
                glo3_wrong()
            }
            mprotect(p, 4096, 0);
            p
        }
    });
    let f = Box::into_raw(Box::new(Fiber {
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
    }));
    // (Its first switch to it returns to `glo3_fiber_start` with the
    // registers below: `r12` the fiber. The stack is then at a multiple of
    // 16, as a call wants it before it is made.)
    // SAFETY: the top of the new stack, written within it.
    unsafe {
        let top = stack.add(FIBER_STACK).cast::<u64>();
        let frame = top.sub(9);
        *frame.add(6) = glo3_fiber_start as *const () as usize as u64;
        *frame.add(7) = 0;
        *frame.add(8) = 0;
        *frame.add(0) = 0; // r15
        *frame.add(1) = 0; // r14
        *frame.add(2) = 0; // r13
        *frame.add(3) = f as u64; // r12
        *frame.add(4) = 0; // rbx
        *frame.add(5) = 0; // rbp
        (*f).sp = frame.cast::<u8>();
    }
    f
}

/// The handler's block of a fiber.
#[no_mangle]
pub extern "C" fn glo3_fiber_data(f: *mut Fiber) -> *mut u8 {
    // SAFETY: `f` is a live fiber.
    unsafe { (*f).data }
}

/// Run a fiber, with `resume` the block it is resumed with (none the first
/// time, or to cancel it), until it gives its value, unwinds or performs:
/// which (`Fiber::state`).
#[no_mangle]
pub extern "C" fn glo3_fiber_run(f: *mut Fiber, resume: *mut u8) -> u64 {
    // SAFETY: `f` is a live fiber, not running.
    unsafe {
        (*f).resume = resume;
        (*f).parent = CURRENT.with(std::cell::Cell::get);
        CURRENT.with(|c| c.set(f));
        glo3_switch(&mut (*f).back, (*f).sp);
        CURRENT.with(|c| c.set((*f).parent));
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
/// (then it unwinds, running its cleanups).
#[no_mangle]
pub extern "C" fn glo3_perform(op: u64, payload: *mut u8) -> *mut u8 {
    let f = CURRENT.with(std::cell::Cell::get);
    if f.is_null() {
        glo3_wrong()
    }
    // SAFETY: `f` is the running fiber.
    unsafe {
        (*f).state = 2;
        (*f).op = op;
        (*f).payload = payload;
        glo3_switch(&mut (*f).sp, (*f).back);
        let r = (*f).resume;
        if r.is_null() {
            glo3_unwind_to(CANCEL_TARGET);
        }
        r
    }
}

/// Unwinding from a resumption cancelled outside (`@drive`).
#[no_mangle]
pub extern "C" fn glo3_unwind_cancel() {
    glo3_unwind_to(CANCEL_TARGET);
}

/// What the fiber performed, and its arguments.
#[no_mangle]
pub extern "C" fn glo3_fiber_op(f: *mut Fiber) -> u64 {
    // SAFETY: `f` is a live fiber.
    unsafe { (*f).op }
}
#[no_mangle]
pub extern "C" fn glo3_fiber_payload(f: *mut Fiber) -> *mut u8 {
    // SAFETY: `f` is a live fiber.
    unsafe { (*f).payload }
}

/// A fiber that is done given back: its stack kept for the next.
#[no_mangle]
pub extern "C" fn glo3_fiber_free(f: *mut Fiber) {
    // SAFETY: `f` is a fiber that is done, freed once.
    unsafe {
        let f = Box::from_raw(f);
        glo3_free(f.data);
        STACKS.with(|s| s.borrow_mut().push(f.stack));
    }
}

/// A resumption given up (`cancel`): its fiber resumed unwinding, each
/// cleanup in it run, then freed. A cleanup may leave for a label in the
/// fiber, which then goes on to its end: what it gives is let go of. One
/// that leaves it for a scope or handler outside goes on unwinding there:
/// whether it does. Of a callable that is not a resumption (its captures'
/// first word is not a fiber's), nothing.
#[no_mangle]
pub extern "C" fn glo3_cancel_callable(env: *mut u8) -> bool {
    if env.is_null() {
        return false;
    }
    let f = env.cast::<Fiber>();
    // SAFETY: a callable's captures are at least a word, or none.
    if unsafe { (*f).magic } != FIBER_MAGIC {
        return false;
    }
    // (What it performs on the way, where a cleanup left for a label in it
    // and it went on, is performed on outside, and it is resumed with what
    // that gives.)
    let mut resume = std::ptr::null_mut();
    let unwinding = loop {
        match glo3_fiber_run(f, resume) {
            1 => break false,
            3 if glo3_target() == CANCEL_TARGET => {
                glo3_clear();
                break false;
            }
            3 => break true,
            // SAFETY: `f` performed and waits.
            _ => resume = unsafe { glo3_perform((*f).op, (*f).payload) },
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
    /// How many threads run the program, and how many of them wait.
    threads: usize,
    waiting: usize,
}

static CELLS: Mutex<Cells> = Mutex::new(Cells { cells: Vec::new(), threads: 1, waiting: 0 });
static FILLED: std::sync::Condvar = std::sync::Condvar::new();

fn cells() -> std::sync::MutexGuard<'static, Cells> {
    CELLS.lock().unwrap_or_else(|e| e.into_inner())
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
        if c.waiting + 1 >= c.threads {
            drop(c);
            glo3_wrong()
        }
        c.waiting += 1;
        c = FILLED.wait(c).unwrap_or_else(|e| e.into_inner());
        c.waiting -= 1;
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
    extern "C" {
        fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    }
    let ctx = Box::into_raw(Box::new(Callback { adapt, code, env, owner: std::thread::current().id() }));
    // (Kept, with what it runs, for as long as the program: C may call it
    // at any time.)
    CALLBACKS.lock().unwrap_or_else(|e| e.into_inner()).push(ctx as usize);
    // The values C gives move over by one, the first becomes `ctx`, and
    // `called_back` is jumped to: mov r9, r8; mov r8, rcx; mov rcx, rdx;
    // mov rdx, rsi; mov rsi, rdi; mov rdi, ctx; mov rax, called_back; jmp rax.
    let mut code: Vec<u8> = vec![
        0x4D, 0x89, 0xC1, 0x49, 0x89, 0xC8, 0x48, 0x89, 0xD1, 0x48, 0x89, 0xF2, 0x48, 0x89, 0xFE, 0x48, 0xBF,
    ];
    code.extend_from_slice(&(ctx as u64).to_le_bytes());
    code.extend_from_slice(&[0x48, 0xB8]);
    code.extend_from_slice(&(called_back as *const () as u64).to_le_bytes());
    code.extend_from_slice(&[0xFF, 0xE0]);
    // SAFETY: a page of its own, readable, writable and executable.
    unsafe {
        let page = mmap(std::ptr::null_mut(), 4096, 7, 0x22, -1, 0);
        if page as isize == -1 {
            glo3_wrong()
        }
        std::ptr::copy_nonoverlapping(code.as_ptr(), page, code.len());
        page as u64
    }
}

// A stack run out of: the page below it touched (a fiber's, `FIBER_STACK`;
// a thread's, below where its stack is) is told from any other fault, and
// the program stops as one that went wrong, saying why, what it wrote so
// far written. (The handler runs on a stack of its own, the thread's
// `sigaltstack`.)

#[repr(C)]
struct SigAction {
    handler: usize,
    mask: [u64; 16],
    flags: i32,
    restorer: usize,
}

#[repr(C)]
struct AltStack {
    sp: *mut u8,
    flags: i32,
    size: usize,
}

extern "C" {
    fn sigaction(sig: i32, act: *const SigAction, old: *mut SigAction) -> i32;
    fn sigaltstack(ss: *const AltStack, old: *mut AltStack) -> i32;
    fn pthread_self() -> usize;
    fn pthread_getattr_np(thread: usize, attr: *mut [u64; 8]) -> i32;
    fn pthread_attr_getstack(attr: *const [u64; 8], addr: *mut *mut u8, size: *mut usize) -> i32;
    fn pthread_attr_destroy(attr: *mut [u64; 8]) -> i32;
    fn write(fd: i32, buf: *const std::ffi::c_void, n: usize) -> isize;
    fn _exit(code: i32) -> !;
}

thread_local! {
    /// The lowest address of the running thread's own stack (not a fiber's).
    static THREAD_LOW: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

const SIGBUS: i32 = 7;
const SIGSEGV: i32 = 11;

/// The handler of the faults a stack run out of makes, for every thread.
fn on_overflow() {
    let act = SigAction {
        handler: overflowed as *const () as usize,
        mask: [0; 16],
        // (SA_SIGINFO, SA_ONSTACK.)
        flags: 4 | 0x0800_0000,
        restorer: 0,
    };
    // SAFETY: a handler as the C library's `sigaction` takes it.
    unsafe {
        sigaction(SIGSEGV, &act, std::ptr::null_mut());
        sigaction(SIGBUS, &act, std::ptr::null_mut());
    }
}

/// The running thread's stack noted, and a stack for the handler.
pub(crate) fn note_stack() {
    // SAFETY: the C library's calls on this thread, each given what it fills.
    unsafe {
        let mut attr = [0u64; 8];
        if pthread_getattr_np(pthread_self(), &mut attr) == 0 {
            let mut addr = std::ptr::null_mut();
            let mut size = 0;
            if pthread_attr_getstack(&attr, &mut addr, &mut size) == 0 {
                THREAD_LOW.with(|l| l.set(addr as usize));
            }
            pthread_attr_destroy(&mut attr);
        }
        const ALT: usize = 64 << 10;
        let sp = mmap(std::ptr::null_mut(), ALT, 3, 0x22, -1, 0);
        if sp as isize != -1 {
            sigaltstack(&AltStack { sp, flags: 0, size: ALT }, std::ptr::null_mut());
        }
    }
}

/// # Safety
/// Called by the system for SIGSEGV or SIGBUS, with what faulted.
unsafe extern "C" fn overflowed(sig: i32, info: *const u8, _ctx: *mut u8) {
    // (The address that faulted, `si_addr`.)
    // SAFETY: the system's `siginfo_t` for this fault.
    let at = unsafe { *(info.add(16) as *const usize) };
    let fiber = CURRENT.with(std::cell::Cell::get);
    let low = THREAD_LOW.with(std::cell::Cell::get);
    let page = 4096;
    let exhausted = if fiber.is_null() {
        low != 0 && at + (1 << 20) >= low && at < low + 16 * page
    } else {
        // SAFETY: the running fiber, alive.
        let base = unsafe { (*fiber).stack } as usize;
        at >= base && at < base + 16 * page
    };
    if !exhausted {
        // (Any other fault: as it would have been.)
        let act = SigAction { handler: 0, mask: [0; 16], flags: 0, restorer: 0 };
        // SAFETY: the default action back; the fault happens again.
        unsafe { sigaction(sig, &act, std::ptr::null_mut()) };
        return;
    }
    // (What was written so far, where the output is not held now.)
    if let Ok(mut io) = IO.try_lock() {
        if let Some(io) = io.as_mut() {
            let _ = io.out.flush();
        }
    }
    let msg = b"the program went wrong: its stack is exhausted\n";
    // SAFETY: a write and an exit, as a signal handler may make them.
    unsafe {
        write(2, msg.as_ptr().cast(), msg.len());
        _exit(2)
    }
}
