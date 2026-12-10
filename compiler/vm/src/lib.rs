//! The Glorious virtual machine.
//!
//! This implements the bytecode semantics defined in
//! `Glorious/Bytecode/Semantics.lean`. Each rule here mirrors a rule there, and
//! the file format is the one written by `Glorious/Bytecode/Encode.lean`. A
//! state the Lean semantics gives no meaning to ends the run with
//! "the program went wrong".
//!
//! The stack is a `Vec` with its top at the end, where the Lean definitions use
//! a list with its top at the front.

use std::collections::{HashMap, VecDeque};
use std::io::{self, BufWriter, Write};
use std::process::ExitCode;
// (Shared between machines on several threads: what one machine makes,
// another may be given, through the cells they share.)
use std::sync::Arc as Rc;
use std::sync::{Condvar, Mutex};

// ---------------------------------------------------------------- values

/// A value as the interpreter holds it (its own: native code lays values out
/// by their types, `docs/abi-3.md`).
#[derive(Clone)]
#[repr(u8)]
pub enum Value {
    Int(i128) = 0,
    Data(Rc<Data>) = 1,
    Clo(Rc<Clo>) = 2,
    Cont(usize) = 3,
    Label(u64) = 4,
    /// A cell, and the steps to take to the part of what it holds that the
    /// reference is to: none for the whole.
    Ref(usize, Path) = 5,
}

/// A step to a field: the constructor the value has to have been built by,
/// plus one, or zero for any; and the field's number.
pub type PathStep = (u64, usize);
pub type Path = Option<Rc<[PathStep]>>;

fn steps(path: &Path) -> &[PathStep] {
    path.as_deref().unwrap_or(&[])
}

/// The part of a value that steps lead to.
fn part<'a>(mut v: &'a Value, path: &[PathStep]) -> Step<&'a Value> {
    for &(built, i) in path {
        match v {
            Value::Data(d) if built == 0 || d.tag == built - 1 => {
                v = d.fields.get(i).ok_or(Stop::Wrong)?
            }
            _ => return wrong(),
        }
    }
    Ok(v)
}

/// The same part, to change: a value that is shared is copied on the way.
fn part_mut<'a>(mut v: &'a mut Value, path: &[PathStep]) -> Step<&'a mut Value> {
    for &(built, i) in path {
        match v {
            Value::Data(d) if built == 0 || d.tag == built - 1 => {
                v = Rc::make_mut(d).fields.get_mut(i).ok_or(Stop::Wrong)?
            }
            _ => return wrong(),
        }
    }
    Ok(v)
}

#[derive(Clone)]
pub struct Data {
    tag: u64,
    fields: Vec<Value>,
}

pub struct Clo {
    func: usize,
    caps: Vec<Value>,
}

fn data(tag: u64, fields: Vec<Value>) -> Value {
    if tag == 0 && fields.is_empty() {
        return unit();
    }
    Value::Data(Rc::new(Data { tag, fields }))
}

/// The value with no parts. There is one, made once.
fn unit() -> Value {
    thread_local! {
        static UNIT: Value = Value::Data(Rc::new(Data { tag: 0, fields: Vec::new() }));
    }
    UNIT.with(Value::clone)
}

// ---------------------------------------------------------------- code

#[derive(Clone, Debug)]
enum Atom {
    Var(usize),
    /// The local, which nothing reads again: its value is moved, not copied.
    /// No file has these; they are found when a program is loaded.
    Take(usize),
    Int(i128),
}

#[derive(Clone, Debug)]
struct Place {
    var: usize,
    path: Vec<usize>,
}

#[derive(Debug, Clone, Copy)]
enum Prim {
    /// An operation on whole numbers of a type `w` bits wide (with a sign if
    /// positive; 0, not said: 64 with one), checked to it (`Glorious.Prim`).
    Int(IntOp, i128),
    /// A whole number of one width as one of another, if it fits.
    Conv(i128, i128),
    /// `x as T` where either is a float, as Rust's `as` (`Glorious.Prim.floatAs`):
    /// of a whole number, of a float, or a float as the other float; widths.
    FloatAs(u64, i128, i128),
    FAdd,
    FSub,
    FMul,
    FDiv,
    FLt,
    FEq,
    FOfInt,
    FToInt,
    FNarrow,
    FWiden,
    FOfDecimal,
    FDigits,
    FExp10,
    FSqrt,
    FRound,
    /// A `[T; N]`'s element at a place, and the array with another there.
    FixedGet,
    FixedSet,
    /// A scalar's value as it is, of another type.
    Cast,
    /// `[x; n]`: `n` of one value; and how many elements a `[T; N]` has.
    FixedOf,
    FixedLen,
}

/// `Prim::Int`'s operations, by the numbers the file writes them with.
#[derive(Debug, Clone, Copy, PartialEq)]
enum IntOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Lt,
    Eq,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Below,
    /// Added, multiplied, wrapping around at the type's bits.
    WAdd,
    WMul,
}

/// Where the constructors of `[T; N]` start (`Glorious.fixedBase`).
const FIXED_BASE: u64 = 6917529027641081856;

/// How a value is laid out in memory (`Glorious.Lay`).
#[derive(Debug, Clone)]
pub enum Lay {
    Int(usize, bool),
    Fields(u64, Vec<(usize, Lay)>),
    Tagged(Vec<(u64, Vec<(usize, Lay)>)>),
    Addr,
    Held,
    Nothing,
    /// A value of a type that holds itself: a pointer to what box `n` of the
    /// program's holds (`Program::boxes`).
    Boxed(usize),
    /// A callable: its code and what it captured, two words.
    Callable,
}

impl Lay {
    /// Whether this machine holds a value of the layout by an id in memory,
    /// as it does for boxes and callables until frames are laid out.
    fn is_held(&self) -> bool {
        matches!(self, Lay::Held | Lay::Boxed(_) | Lay::Callable)
    }
}

#[derive(Debug, Clone)]
pub struct Laid {
    size: usize,
    align: usize,
    lay: Lay,
}

#[derive(Debug, Clone)]
enum MemOp {
    Load,
    Store,
    Swap,
    Tag,
    Focus,
    /// Memory by address.
    Alloc,
    Free,
    Realloc,
    /// `Alloc` and `Realloc` of a block the program writes before it reads
    /// (natively not made zero): here as they are.
    AllocUnset,
    ReallocUnset,
    /// Whether so many bytes at two addresses differ: 0 where the same.
    Differ,
    /// A raw pointer so many bytes on.
    Offset,
    ReadBits,
    WriteBits,
    Copy,
    /// What the typed lowering makes a number: here, nothing.
    SizeOf,
    AlignOf,
    Deref,
    /// Where the program's static block `i` is.
    StaticAt,
    /// Where a `[T; N]` a reference is to is, as a `*mut T`.
    AddressOf,
    /// Those of a reference that is an address, of a value laid out so.
    LoadL(Rc<Lay>),
    StoreL(Rc<Lay>),
    SwapL(Rc<Lay>),
    TagL(Rc<Lay>),
    FocusL(Rc<Lay>),
    /// An atomic access of what a raw pointer points to, a fence, a
    /// futex's wait and wake (`Glorious.MemOp.atomic`): here, only of a
    /// value laid out so (`AtomicL`).
    Atomic(u64),
    AtomicL(u64, Rc<Lay>),
}

#[derive(Clone, Debug)]
enum Rhs {
    Atom(Atom),
    Prim(Prim, Vec<Atom>),
    Construct(u64, Vec<Atom>),
    Place(Place),
    Closure(usize, Vec<Atom>),
}

#[derive(Clone, Debug)]
enum Instr {
    Op(Rhs),
    Call(Atom, Vec<Atom>),
    Tail(Atom, Vec<Atom>),
    Ret(Atom),
    Handle { ret: usize, ops: Vec<(u64, usize)>, caps: Vec<Atom>, thunk: Atom, tail: bool },
    Raise(u64, Vec<Atom>),
    Perform(u64, Vec<Atom>),
    Label { thunk: Atom, tail: bool },
    Guard { cleanup: Atom, thunk: Atom, tail: bool },
    Cancel(Atom),
    Host(u64, Vec<Atom>),
    TestCtor(Place, u64, usize, usize),
    TestInt(Place, i128, usize),
    Mem(MemOp, Vec<Atom>),
    Cell { init: Atom, thunk: Atom, tail: bool, lay: Option<Rc<Laid>> },
    Lend { uniq: u8, r: Atom, thunk: Atom, pre: Vec<Atom>, post: Vec<Atom> },
    /// A call of a function that is known (`Compile.compileTm`'s `callFn`):
    /// its locals are these values.
    CallFn(usize, Vec<Atom>),
    /// The same as the last thing the activation does.
    TailFn(usize, Vec<Atom>),
    /// Where a test that fails in a block's last clause goes: the program
    /// has gone wrong.
    Stuck,
    /// A block (`Core.Tm.case`): its clauses follow, in these locals; what
    /// it gives goes on after the next so many instructions, the locals
    /// back to as many as there are now. Nothing in its clauses ends the
    /// activation (`Core.Blocks` makes them so).
    Block(usize),
    /// The function's own last call of itself, with the captures it has
    /// (`Compile.compileTm`): its locals these and then its so many
    /// captures, and back to its start.
    Restart(Vec<Atom>, usize),
    /// A loop under a handler (`Core.Tm.repeat`): a return frame that goes
    /// on after the next so many instructions, then the handler, which runs
    /// the instructions after this again, the locals back to as many as
    /// now, each time they give a value.
    Repeat { ret: usize, ops: Vec<(u64, usize)>, caps: Vec<Atom>, skip: usize },
}

// ---------------------------------------------------------------- decoding

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
    /// The layouts the instructions name by place (format 9); none where
    /// each is written where it is named (a loaded program, `image`).
    lays: Option<Vec<Rc<Lay>>>,
}

type Decoded<T> = Result<T, String>;

impl Reader<'_> {
    fn byte(&mut self) -> Decoded<u8> {
        let b = *self.bytes.get(self.pos).ok_or("unexpected end of file")?;
        self.pos += 1;
        Ok(b)
    }

    /// Little-endian base 128; every byte but the last has its top bit set.
    fn nat(&mut self) -> Decoded<u64> {
        let mut result: u64 = 0;
        let mut shift = 0u32;
        loop {
            let b = self.byte()?;
            let chunk = u64::from(b & 0x7f);
            if shift >= 64 || (chunk << shift) >> shift != chunk {
                return Err("number does not fit in 64 bits".into());
            }
            result |= chunk << shift;
            if b < 128 {
                return Ok(result);
            }
            shift += 7;
        }
    }

    fn index(&mut self) -> Decoded<usize> {
        usize::try_from(self.nat()?).map_err(|_| "index too large".into())
    }

    /// A number of up to 128 bits, in the same form.
    fn wide(&mut self) -> Decoded<u128> {
        let mut result: u128 = 0;
        let mut shift = 0u32;
        loop {
            let b = self.byte()?;
            let chunk = u128::from(b & 0x7f);
            if shift >= 128 || (chunk << shift) >> shift != chunk {
                return Err("number does not fit in 128 bits".into());
            }
            result |= chunk << shift;
            if b < 128 {
                return Ok(result);
            }
            shift += 7;
        }
    }

    /// Zigzag: `2m` is `m`, `2m + 1` is `-(m + 1)`.
    fn int(&mut self) -> Decoded<i128> {
        let z = self.wide()?;
        let half = (z >> 1) as i128;
        Ok(if z & 1 == 0 { half } else { -half - 1 })
    }

    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Decoded<T>) -> Decoded<Vec<T>> {
        let len = self.index()?;
        let mut out = Vec::with_capacity(len.min(1 << 16));
        for _ in 0..len {
            out.push(item(self)?);
        }
        Ok(out)
    }

    fn atom(&mut self) -> Decoded<Atom> {
        match self.byte()? {
            0 => Ok(Atom::Var(self.index()?)),
            1 => Ok(Atom::Int(self.int()?)),
            // (Only a program already loaded has these: `image.rs`.)
            2 => Ok(Atom::Take(self.index()?)),
            t => Err(format!("unknown operand tag {t}")),
        }
    }

    fn atoms(&mut self) -> Decoded<Vec<Atom>> {
        self.list(Self::atom)
    }

    fn place(&mut self) -> Decoded<Place> {
        let var = self.index()?;
        let path = self.list(Self::index)?;
        Ok(Place { var, path })
    }

    fn prim(&mut self) -> Decoded<Prim> {
        match self.byte()? {
            8 => Ok(Prim::FAdd),
            9 => Ok(Prim::FSub),
            10 => Ok(Prim::FMul),
            11 => Ok(Prim::FDiv),
            12 => Ok(Prim::FLt),
            13 => Ok(Prim::FEq),
            14 => Ok(Prim::FOfInt),
            15 => Ok(Prim::FToInt),
            16 => Ok(Prim::FNarrow),
            17 => Ok(Prim::FWiden),
            18 => Ok(Prim::FOfDecimal),
            19 => Ok(Prim::FDigits),
            20 => Ok(Prim::FExp10),
            21 => Ok(Prim::FSqrt),
            22 => Ok(Prim::FRound),
            47 => {
                let op = match self.byte()? {
                    0 => IntOp::Add,
                    1 => IntOp::Sub,
                    2 => IntOp::Mul,
                    3 => IntOp::Div,
                    4 => IntOp::Rem,
                    5 => IntOp::Lt,
                    6 => IntOp::Eq,
                    7 => IntOp::And,
                    8 => IntOp::Or,
                    9 => IntOp::Xor,
                    10 => IntOp::Shl,
                    11 => IntOp::Shr,
                    12 => IntOp::Below,
                    13 => IntOp::WAdd,
                    14 => IntOp::WMul,
                    op => return Err(format!("unknown operation on whole numbers {op}")),
                };
                Ok(Prim::Int(op, self.int()?))
            }
            48 => {
                let src = self.int()?;
                Ok(Prim::Conv(src, self.int()?))
            }
            49 => {
                let kind = self.nat()?;
                let src = self.int()?;
                Ok(Prim::FloatAs(kind, src, self.int()?))
            }
            // (A bundle's: as the intrinsics of `[T; N]` below.)
            40 => Ok(Prim::FixedGet),
            41 => Ok(Prim::FixedSet),
            45 => {
                let _bits = self.int()?;
                let _into = self.byte()?;
                Ok(Prim::Cast)
            }
            // `[T; N]`'s.
            46 => match self.nat()? {
                0 => Ok(Prim::FixedOf),
                2 => Ok(Prim::FixedGet),
                3 => Ok(Prim::FixedSet),
                4 => Ok(Prim::FixedLen),
                op => Err(format!("unknown intrinsic of `[T; N]` {op}")),
            },
            t => Err(format!("unknown intrinsic {t}")),
        }
    }

    fn rhs(&mut self) -> Decoded<Rhs> {
        match self.byte()? {
            0 => Ok(Rhs::Atom(self.atom()?)),
            1 => {
                let p = self.prim()?;
                Ok(Rhs::Prim(p, self.atoms()?))
            }
            2 => {
                let tag = self.nat()?;
                Ok(Rhs::Construct(tag, self.atoms()?))
            }
            3 => Ok(Rhs::Place(self.place()?)),
            4 => {
                let func = self.index()?;
                Ok(Rhs::Closure(func, self.atoms()?))
            }
            t => Err(format!("unknown computation tag {t}")),
        }
    }

    fn handle(&mut self, tail: bool) -> Decoded<Instr> {
        let ret = self.index()?;
        let ops = self.list(|r| Ok((r.nat()?, r.index()?)))?;
        let caps = self.atoms()?;
        let thunk = self.atom()?;
        Ok(Instr::Handle { ret, ops, caps, thunk, tail })
    }

    fn guard(&mut self, tail: bool) -> Decoded<Instr> {
        let cleanup = self.atom()?;
        let thunk = self.atom()?;
        Ok(Instr::Guard { cleanup, thunk, tail })
    }

    fn cell(&mut self, tail: bool, laid: bool) -> Decoded<Instr> {
        let lay = if laid { Some(Rc::new(self.laid()?)) } else { None };
        let init = self.atom()?;
        let thunk = self.atom()?;
        Ok(Instr::Cell { init, thunk, tail, lay })
    }

    fn fields(&mut self) -> Decoded<Vec<(usize, Lay)>> {
        let n = self.nat()?;
        (0..n).map(|_| Ok((self.nat()? as usize, self.lay()?))).collect()
    }

    fn lay(&mut self) -> Decoded<Lay> {
        match self.byte()? {
            0 => {
                let n = self.nat()? as usize;
                Ok(Lay::Int(n, self.byte()? == 1))
            }
            1 => {
                let tag = self.nat()?;
                Ok(Lay::Fields(tag, self.fields()?))
            }
            2 => {
                let n = self.nat()?;
                let cs = (0..n).map(|_| Ok((self.nat()?, self.fields()?))).collect::<Decoded<Vec<_>>>()?;
                Ok(Lay::Tagged(cs))
            }
            3 => Ok(Lay::Addr),
            4 => Ok(Lay::Held),
            5 => Ok(Lay::Nothing),
            6 => Ok(Lay::Boxed(self.nat()? as usize)),
            7 => Ok(Lay::Callable),
            t => Err(format!("unknown layout {t}")),
        }
    }

    /// A layout by its place in the file's table.
    fn lay_at(&mut self) -> Decoded<Rc<Lay>> {
        if self.lays.is_none() {
            return Ok(Rc::new(self.lay()?));
        }
        let i = self.nat()? as usize;
        self.lays.as_ref().and_then(|ls| ls.get(i).cloned()).ok_or_else(|| format!("no layout {i} in the table"))
    }

    fn laid(&mut self) -> Decoded<Laid> {
        let size = self.nat()? as usize;
        let align = self.nat()? as usize;
        Ok(Laid { size, align, lay: (*self.lay_at()?).clone() })
    }

    fn instr(&mut self) -> Decoded<Instr> {
        match self.byte()? {
            0 => Ok(Instr::Op(self.rhs()?)),
            1 => {
                let f = self.atom()?;
                Ok(Instr::Call(f, self.atoms()?))
            }
            2 => {
                let f = self.atom()?;
                Ok(Instr::Tail(f, self.atoms()?))
            }
            3 => Ok(Instr::Ret(self.atom()?)),
            4 => self.handle(false),
            5 => self.handle(true),
            6 => {
                let op = self.nat()?;
                Ok(Instr::Raise(op, self.atoms()?))
            }
            7 => {
                let op = self.nat()?;
                Ok(Instr::Perform(op, self.atoms()?))
            }
            8 => Ok(Instr::Label { thunk: self.atom()?, tail: false }),
            9 => Ok(Instr::Label { thunk: self.atom()?, tail: true }),
            10 => self.guard(false),
            11 => self.guard(true),
            12 => Ok(Instr::Cancel(self.atom()?)),
            13 => {
                let id = self.nat()?;
                Ok(Instr::Host(id, self.atoms()?))
            }
            14 => {
                let pl = self.place()?;
                let tag = self.nat()?;
                let arity = self.index()?;
                Ok(Instr::TestCtor(pl, tag, arity, self.index()?))
            }
            15 => {
                let pl = self.place()?;
                let n = self.int()?;
                Ok(Instr::TestInt(pl, n, self.index()?))
            }
            16 => {
                let op = match self.byte()? {
                    0 => MemOp::Load,
                    1 => MemOp::Store,
                    2 => MemOp::Swap,
                    3 => MemOp::Tag,
                    4 => MemOp::Focus,
                    5 => MemOp::Alloc,
                    6 => MemOp::Free,
                    7 => MemOp::ReadBits,
                    8 => MemOp::WriteBits,
                    9 => MemOp::Copy,
                    15 => MemOp::SizeOf,
                    16 => MemOp::AlignOf,
                    17 => MemOp::Deref,
                    18 => MemOp::StaticAt,
                    19 => MemOp::AddressOf,
                    20 => MemOp::Realloc,
                    21 => MemOp::Offset,
                    22 => MemOp::AllocUnset,
                    23 => MemOp::ReallocUnset,
                    24 => MemOp::Differ,
                    10 => MemOp::LoadL(self.lay_at()?),
                    11 => MemOp::StoreL(self.lay_at()?),
                    12 => MemOp::SwapL(self.lay_at()?),
                    13 => MemOp::TagL(self.lay_at()?),
                    14 => MemOp::FocusL(self.lay_at()?),
                    25 => MemOp::Atomic(self.nat()?),
                    26 => {
                        let k = self.nat()?;
                        MemOp::AtomicL(k, self.lay_at()?)
                    }
                    t => return Err(format!("unknown memory operation {t}")),
                };
                Ok(Instr::Mem(op, self.atoms()?))
            }
            17 => self.cell(false, false),
            18 => self.cell(true, false),
            20 => self.cell(false, true),
            21 => self.cell(true, true),
            19 => {
                // Borrow kind: 0 = shared (&T), 1 = mutable (&mut T), 2 = interior-mutable (&UnsafeCell<T>).
                let uniq = self.byte()?;
                if uniq > 2 {
                    return Err(format!("unknown kind of borrow {uniq}"));
                }
                let r = self.atom()?;
                let thunk = self.atom()?;
                let pre = self.atoms()?;
                let post = self.atoms()?;
                Ok(Instr::Lend { uniq, r, thunk, pre, post })
            }
            22 => Ok(Instr::Block(self.index()?)),
            23 => Ok(Instr::Stuck),
            27 => {
                let ret = self.index()?;
                let ops = self.list(|r| Ok((r.nat()?, r.index()?)))?;
                let caps = self.atoms()?;
                let skip = self.index()?;
                Ok(Instr::Repeat { ret, ops, caps, skip })
            }
            26 => {
                let args = self.atoms()?;
                let caps = self.index()?;
                Ok(Instr::Restart(args, caps))
            }
            24 | 25 => {
                let call = self.bytes[self.pos - 1] == 24;
                let f = self.index()?;
                let xs = self.atoms()?;
                Ok(if call { Instr::CallFn(f, xs) } else { Instr::TailFn(f, xs) })
            }
            t => Err(format!("unknown instruction {t}")),
        }
    }

    fn code(&mut self) -> Decoded<Vec<Instr>> {
        self.list(Self::instr)
    }

    /// A function's code and, after it, where each of its clauses starts with
    /// its locals' layouts (format 10).
    fn function(&mut self) -> Decoded<(Vec<Instr>, Vec<ClauseLays>)> {
        let code = self.code()?;
        let lays = self.list(|r: &mut Reader| {
            let at = r.nat()? as usize;
            Ok((at, r.list(Reader::laid)?))
        })?;
        Ok((code, lays))
    }

    fn string(&mut self) -> Decoded<String> {
        let bytes = self.list(Self::byte)?;
        String::from_utf8(bytes).map_err(|_| "a name is not valid UTF-8".into())
    }
}

// ------------------------------------------------------------ last readings

impl Instr {
    /// The operands of an instruction that are values of locals.
    fn atoms_mut(&mut self) -> Vec<&mut Atom> {
        match self {
            Instr::Op(Rhs::Atom(a)) => vec![a],
            Instr::Op(Rhs::Prim(_, xs))
            | Instr::Op(Rhs::Construct(_, xs))
            | Instr::Op(Rhs::Closure(_, xs)) => xs.iter_mut().collect(),
            Instr::Op(Rhs::Place(_)) => vec![],
            Instr::Call(f, xs) | Instr::Tail(f, xs) => {
                std::iter::once(f).chain(xs.iter_mut()).collect()
            }
            Instr::Ret(a) | Instr::Cancel(a) => vec![a],
            Instr::Handle { caps, thunk, .. } => {
                caps.iter_mut().chain(std::iter::once(thunk)).collect()
            }
            Instr::Raise(_, xs)
            | Instr::Perform(_, xs)
            | Instr::Host(_, xs)
            | Instr::Mem(_, xs)
            | Instr::CallFn(_, xs)
            | Instr::TailFn(_, xs)
            | Instr::Restart(xs, _) => xs.iter_mut().collect(),
            Instr::Stuck | Instr::Block(_) => vec![],
            Instr::Repeat { caps, .. } => caps.iter_mut().collect(),
            Instr::Label { thunk, .. } => vec![thunk],
            Instr::Guard { cleanup, thunk, .. } => vec![cleanup, thunk],
            Instr::TestCtor(..) | Instr::TestInt(..) => vec![],
            Instr::Cell { init, thunk, .. } => vec![init, thunk],
            Instr::Lend { r, thunk, pre, post, .. } => {
                [r, thunk].into_iter().chain(pre.iter_mut()).chain(post.iter_mut()).collect()
            }
        }
    }

    /// The local an instruction reads a field of, if it reads one.
    fn place_var(&self) -> Option<usize> {
        match self {
            Instr::Op(Rhs::Place(pl)) | Instr::TestCtor(pl, ..) | Instr::TestInt(pl, ..) => {
                Some(pl.var)
            }
            _ => None,
        }
    }

    /// Where a test goes when it fails.
    fn fail(&self) -> Option<usize> {
        match self {
            Instr::TestCtor(_, _, _, fail) | Instr::TestInt(_, _, fail) => Some(*fail),
            _ => None,
        }
    }

    /// Does the activation end here, with nothing of it run afterwards?
    fn last(&self) -> bool {
        match self {
            Instr::Tail(..) | Instr::TailFn(..) | Instr::Ret(_) | Instr::Raise(..) | Instr::Stuck | Instr::Restart(..) => true,
            Instr::Handle { tail, .. }
            | Instr::Label { tail, .. }
            | Instr::Guard { tail, .. }
            | Instr::Cell { tail, .. } => *tail,
            _ => false,
        }
    }
}

/// Of each instruction in a block's clauses (`Instr::Block`), where what the
/// innermost block gives goes on. What a block's clauses run is what is
/// reached from its first, by any way on but into a block within (whose
/// clauses are its own), wherever it is in the code: the optimizer writes
/// code in place of calls at the end, and jumps there.
fn block_conts(code: &[Instr]) -> Vec<Option<usize>> {
    let n = code.len();
    let mut conts = vec![None; n];
    for (pc, instr) in code.iter().enumerate() {
        // (A loop's body gives back to its start.)
        let cont = match instr {
            Instr::Block(skip) => pc + 1 + skip,
            Instr::Repeat { .. } => pc + 1,
            _ => continue,
        };
        let mut seen = vec![false; n];
        let mut todo = vec![pc + 1];
        while let Some(q) = todo.pop() {
            if q >= n || seen[q] {
                continue;
            }
            seen[q] = true;
            match &code[q] {
                Instr::Ret(_) => conts[q] = Some(cont),
                Instr::Block(inner) | Instr::Repeat { skip: inner, .. } => todo.push(q + 1 + inner),
                i => {
                    if !i.last() {
                        todo.push(q + 1);
                    }
                    todo.extend(i.fail());
                }
            }
        }
    }
    conts
}

/// Where an instruction may be followed from: the next, where its test
/// fails, where it jumps; a block, its clauses and where it goes on; what a
/// block's clause gives back, where the block goes on.
fn follows(code: &[Instr], conts: &[Option<usize>], pc: usize) -> Vec<usize> {
    match &code[pc] {
        Instr::Block(skip) => vec![pc + 1, pc + 1 + skip],
        Instr::Restart(..) => vec![0],
        Instr::Repeat { skip, .. } => vec![pc + 1, pc + 1 + skip],
        Instr::Ret(_) => conts[pc].into_iter().collect(),
        instr => {
            let mut out = Vec::new();
            if !instr.last() {
                out.push(pc + 1);
            }
            out.extend(instr.fail());
            out
        }
    }
}

/// Does the instruction give a value, which is then the next local?
fn pushes(instr: &Instr) -> bool {
    !instr.last()
        && instr.fail().is_none()
        && !matches!(instr, Instr::Block(_) | Instr::Repeat { .. })
}

/// How many locals there are before each instruction, if the code agrees
/// with itself about that.
fn heights(code: &[Instr], start: usize) -> Option<Vec<usize>> {
    let n = code.len();
    let mut h: Vec<Option<usize>> = vec![None; n + 1];
    h[0] = Some(start);
    let set = |h: &mut Vec<Option<usize>>, at: usize, v: usize| -> bool {
        match h[at] {
            Some(old) => old == v,
            None => {
                h[at] = Some(v);
                true
            }
        }
    };
    for pc in 0..n {
        let Some(here) = h[pc] else { continue };
        let instr = &code[pc];
        let ok = match instr {
            Instr::Block(skip) => pc + 1 + skip <= n && set(&mut h, pc + 1, here) && set(&mut h, pc + 1 + skip, here + 1),
            Instr::Restart(args, caps) => set(&mut h, 0, args.len() + caps),
            Instr::Repeat { skip, .. } => pc + 1 + skip <= n && set(&mut h, pc + 1, here) && set(&mut h, pc + 1 + skip, here + 1),
            _ => {
                let through = instr.last() || set(&mut h, pc + 1, here + usize::from(pushes(instr)));
                through && instr.fail().is_none_or(|t| t <= n && set(&mut h, t, here))
            }
        };
        if !ok {
            return None;
        }
    }
    Some(h.into_iter().map(|x| x.unwrap_or(usize::MAX)).collect())
}

/// A set of locals, one bit each.
#[derive(Clone, PartialEq)]
struct Locals(Vec<u64>);

impl Locals {
    fn new(words: usize) -> Self {
        Locals(vec![0; words])
    }
    fn insert(&mut self, i: usize) {
        if let Some(w) = self.0.get_mut(i / 64) {
            *w |= 1 << (i % 64);
        }
    }
    fn contains(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|w| w & (1 << (i % 64)) != 0)
    }
}

/// The locals read from each instruction on, a move counting as a reading.
/// Code may go back, so this is gone over until nothing changes. Where the
/// number of locals the code starts with is known, so is the local each
/// instruction makes, and a local is not read before it is made.
fn read_from(code: &mut [Instr], start: Option<usize>) -> Vec<Locals> {
    let n = code.len();
    let made: Vec<Option<usize>> = match start.and_then(|s| heights(code, s)) {
        Some(h) => (0..n).map(|pc| (pushes(&code[pc]) && h[pc] != usize::MAX).then_some(h[pc])).collect(),
        None => vec![None; n],
    };
    let reads: Vec<Vec<usize>> = (0..n)
        .map(|pc| {
            let mut r: Vec<usize> = code[pc].place_var().into_iter().collect();
            for a in code[pc].atoms_mut() {
                if let Atom::Var(i) | Atom::Take(i) = *a {
                    r.push(i);
                }
            }
            r
        })
        .collect();
    let most = reads.iter().flatten().copied().max().unwrap_or(0);
    let words = most / 64 + 1;
    let conts = block_conts(code);
    let nexts: Vec<Vec<usize>> = (0..n).map(|pc| follows(code, &conts, pc).into_iter().filter(|&x| x <= n).collect()).collect();
    let mut from: Vec<Locals> = vec![Locals::new(words); n + 1];
    // (One set worked in, swapped in where it differs: no allocation per
    // instruction.)
    let mut here = Locals::new(words);
    loop {
        let mut changed = false;
        for pc in (0..n).rev() {
            here.0.iter_mut().for_each(|w| *w = 0);
            for &next in &nexts[pc] {
                for (w, o) in here.0.iter_mut().zip(from[next].0.iter()) {
                    *w |= *o;
                }
            }
            // (What this instruction makes is not read before it.)
            if let Some(m) = made[pc] {
                if let Some(w) = here.0.get_mut(m / 64) {
                    *w &= !(1 << (m % 64));
                }
            }
            for &i in &reads[pc] {
                here.insert(i);
            }
            if here != from[pc] {
                std::mem::swap(&mut here, &mut from[pc]);
                changed = true;
            }
        }
        if !changed {
            return from;
        }
    }
}

/// Make each reading of a local that nothing reads afterwards a move.
fn mark_takes(code: &mut [Instr], start: Option<usize>) {
    let from = read_from(code, start);
    let n = code.len();
    let words = from.first().map_or(1, |l| l.0.len());
    let conts = block_conts(code);
    for pc in 0..n {
        let mut after = Locals::new(words);
        for next in follows(code, &conts, pc) {
            if next <= n {
                for (w, o) in after.0.iter_mut().zip(from[next].0.iter()) {
                    *w |= *o;
                }
            }
        }
        let place = code[pc].place_var();
        let mut times: Vec<(usize, usize)> = Vec::new();
        for a in code[pc].atoms_mut() {
            if let Atom::Var(i) = a {
                match times.iter_mut().find(|(j, _)| j == i) {
                    Some((_, c)) => *c += 1,
                    None => times.push((*i, 1)),
                }
            }
        }
        for a in code[pc].atoms_mut() {
            if let Atom::Var(i) = *a {
                let once = times.iter().any(|&(j, c)| j == i && c == 1);
                if !after.contains(i) && once && place != Some(i) {
                    *a = Atom::Take(i);
                }
            }
        }
    }
}

/// Where a clause's code starts, with its locals' layouts by their numbers.
type ClauseLays = (usize, Vec<Laid>);

struct Program {
    names: Vec<String>,
    /// The functions, followed by the main code.
    codes: Vec<Vec<Instr>>,
    /// How many locals each function starts with, where the file says.
    starts: Vec<Option<usize>>,
    /// Which of `codes` is the main code: the last as the file has them.
    /// Functions made when the program is loaded come after it.
    main: usize,
    /// For each function whose closures say how they are destroyed, the
    /// function that destroys what one captured.
    drops: HashMap<usize, usize>,
    /// Each function's name, by its index.
    fn_names: Vec<String>,
    /// The bytes the program has from its start, each block's, and where
    /// each was put in memory when the program was read.
    statics: Vec<Vec<u8>>,
    static_at: Vec<usize>,
    /// Each function's clauses' layouts, and the main code's locals' (one
    /// clause at 0), as the file has them; none for functions made when the
    /// program is loaded. Not read yet: what generation 3 lays frames out by.
    #[allow(dead_code)]
    lays: Vec<Vec<ClauseLays>>,
    /// What each box holds (`Lay::Boxed`), as the file has them.
    #[allow(dead_code)]
    boxes: Vec<Laid>,
}

/// The program's static blocks put in memory, each in a block of its own
/// that is never freed: where each is.
fn place_statics(statics: &[Vec<u8>]) -> Vec<usize> {
    statics
        .iter()
        .map(|b| {
            let layout = std::alloc::Layout::from_size_align(b.len().max(1), 1).expect("a static block");
            // SAFETY: the layout's size is not zero.
            let at = unsafe { std::alloc::alloc_zeroed(layout) };
            // SAFETY: the block has room for the bytes.
            unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), at, b.len()) };
            blocks().insert(at as usize, layout);
            at as usize
        })
        .collect()
}

fn decode(bytes: &[u8]) -> Decoded<Program> {
    if bytes.len() < 5 || &bytes[..4] != b"GLBC" {
        return Err("not a Glorious bytecode file".into());
    }
    if bytes[4] != 12 {
        return Err(format!("unsupported bytecode version {}", bytes[4]));
    }
    let mut r = Reader { bytes, pos: 5, lays: None };
    let names = r.list(Reader::string)?;
    let fn_names = r.list(Reader::string)?;
    // The layouts, each once, before what names them.
    r.lays = Some(r.list(Reader::lay)?.into_iter().map(Rc::new).collect());
    let boxes = r.list(Reader::laid)?;
    let (mut codes, mut lays): (Vec<_>, Vec<_>) = r.list(Reader::function)?.into_iter().unzip();
    codes.push(r.code()?);
    let mut drops = HashMap::new();
    for _ in 0..r.nat()? {
        let f = r.nat()? as usize;
        let d = r.nat()? as usize;
        if f + 1 >= codes.len() || d + 1 >= codes.len() {
            return Err("a destructor names no function".into());
        }
        // As `List.lookup`: the first entry for a function is the one used.
        drops.entry(f).or_insert(d);
    }
    let statics: Vec<Vec<u8>> = r.list(|r: &mut Reader| r.list(|r: &mut Reader| Ok(r.nat()? as u8)))?;
    let static_at = place_statics(&statics);
    lays.push(vec![(0, r.list(Reader::laid)?)]);
    // What follows the program, if anything does: how many locals each
    // function starts with, and one more, or zero where that is not known.
    let mut starts = vec![None; codes.len()];
    if r.pos != bytes.len() {
        for (f, n) in r.list(Reader::nat)?.into_iter().enumerate() {
            if f + 1 < codes.len() && n > 0 {
                starts[f] = Some(n as usize - 1);
            }
        }
        // The main code starts with none.
        *starts.last_mut().unwrap() = Some(0);
    }
    if r.pos != bytes.len() {
        return Err("trailing bytes after the program".into());
    }
    // (Each reading of a local nothing reads afterwards a move: where how
    // many locals a function starts with is known, each one made is known
    // too, and is not read before it is.)
    for (code, start) in codes.iter_mut().zip(&starts) {
        mark_takes(code, *start);
    }
    let main = codes.len() - 1;
    Ok(Program { names, fn_names, codes, starts, main, drops, statics, static_at, lays, boxes })
}

// ---------------------------------------------------------------- machine

struct Handler {
    ret: usize,
    ops: Vec<(u64, usize)>,
    caps: Vec<Value>,
}

/// Where an exit is going: a label scope or a handler, by its identity.
#[derive(Clone, Copy, PartialEq)]
enum Target {
    Label(u64),
    Handler(u64),
}

/// What an exit does once it has arrived and removed its target.
enum After {
    Yield(Value),
    Invoke { func: usize, caps: Vec<Value>, args: Vec<Value> },
}

enum Frame {
    /// Where to continue after a call returns, and the locals to restore.
    Ret { code: usize, pc: usize, locals: Vec<Value> },
    /// The delimiter of an installed handler, with its identity.
    Handler { id: u64, handler: Rc<Handler> },
    /// The scope of a label.
    Label(u64),
    /// A cleanup that runs when the computation above it is left.
    Guard { func: usize, caps: Vec<Value> },
    /// The scope of a memory cell: the cell is released when this frame is removed.
    Cell(usize),
    /// A pending result: what is delivered here is discarded and this is delivered.
    Yield(Value),
    /// An exit in progress: a cleanup was running above this frame. What it
    /// delivers is discarded and the exit continues towards its target.
    Exit { target: Target, after: After },
    /// Below this, a foreign function is waiting for what it called to give
    /// a value. Nothing passes it but that value: no effect, no exit.
    Boundary,
    /// Where a block's value goes (`Instr::Block`): on at `pc` of the same
    /// code, the locals back to `keep` and the value after them.
    Block { pc: usize, keep: usize },
    /// An installed handler a loop runs under (`Instr::Repeat`): what is
    /// delivered to it runs `code` from `pc` again, the locals back to `keep`.
    Loop { id: u64, handler: Rc<Handler>, code: usize, pc: usize, keep: usize },
}

impl Frame {
    fn is_target(&self, target: Target) -> bool {
        match (self, target) {
            (Frame::Label(id), Target::Label(wanted)) => *id == wanted,
            (Frame::Handler { id, .. } | Frame::Loop { id, .. }, Target::Handler(wanted)) => *id == wanted,
            _ => false,
        }
    }
}

/// Why the machine stopped.
enum Stop {
    Halt(Value),
    Wrong,
    /// What a foreign function called has given its value.
    Back(Value),
}

type Step<T> = Result<T, Stop>;

fn wrong<T>() -> Step<T> {
    Err(Stop::Wrong)
}

// The foreign boundary. Nothing here is checked: an address is whatever the
// program says it is, and a foreign function is whatever the name finds.

#[cfg(unix)]
extern "C" {
    fn dlsym(handle: *mut u8, symbol: *const u8) -> *mut u8;
    fn dlopen(name: *const u8, flags: i32) -> *mut u8;
}

extern "C" {
    fn fflush(stream: *mut u8) -> i32;
}

// (Windows has neither: there the VM finds no foreign function. The
// runtime, `rt3`, built for Windows, holds the VM, and does not call them.)
#[cfg(windows)]
unsafe fn dlsym(_handle: *mut u8, _symbol: *const u8) -> *mut u8 {
    std::ptr::null_mut()
}
#[cfg(windows)]
unsafe fn dlopen(_name: *const u8, _flags: i32) -> *mut u8 {
    std::ptr::null_mut()
}

/// The low `width` bits of what C gave: with a sign if `width` is positive,
/// without one if it is negative.
fn sized(raw: u128, width: i128) -> i128 {
    let bits = width.unsigned_abs() as u32;
    if bits == 0 || bits >= 128 {
        return raw as i128;
    }
    let low = raw & ((1u128 << bits) - 1);
    if width > 0 && low >> (bits - 1) == 1 {
        (low as i128) - (1i128 << bits)
    } else {
        low as i128
    }
}

/// Which constructor built the value a path of field numbers leads to in
/// `at`; -1 where it leads nowhere.
fn tag_at(mut at: &Value, path: &[Value]) -> Value {
    for step in path {
        let next = match (at, step) {
            (Value::Data(d), Value::Int(i)) => usize::try_from(*i).ok().and_then(|i| d.fields.get(i)),
            _ => None,
        };
        match next {
            Some(v) => at = v,
            None => return Value::Int(-1),
        }
    }
    match at {
        Value::Data(d) => Value::Int(i128::from(d.tag)),
        _ => Value::Int(-1),
    }
}

/// Where memory by address starts (`Glorious.memBase`): an address of a cell
/// of memory is past any cell's number.
const MEM_BASE: usize = 1 << 40;

/// What marks a reference written in memory as one that is held (`Glorious.heldRefBit`).
const HELD_REF: u64 = 1 << 63;

/// A value written in memory where the program is not laid out (`Lay::is_held`:
/// a box, a callable, a reference into a held value): kept for the rest of
/// the run, its address the id written. Every machine of the program reads
/// the same one: what one thread writes in memory and passes through a cell
/// another reads (a table of each machine's own gave the reader whatever its
/// own table had under the id).
fn hold(v: Value) -> u64 {
    Box::into_raw(Box::new(v)) as u64
}

/// Where `hold` kept what it gave `id` for. An id is read from memory: one
/// no `hold` gave (memory a program wrote itself, under `unsafe`) is a fault
/// of the program the VM may not catch.
fn held_at(id: u64) -> Step<*mut Value> {
    if id == 0 || !id.is_multiple_of(std::mem::align_of::<Value>() as u64) {
        return wrong();
    }
    Ok(id as *mut Value)
}

/// What `hold` kept under `id`.
fn held<'a>(id: u64) -> Step<&'a Value> {
    // SAFETY: `id` is what `hold` gave, never let go of; the memory it was
    // read from is one machine's at a time (`docs/concurrency.md` §6).
    held_at(id).map(|p| unsafe { &*p })
}

/// What `hold` kept under `id`, to change.
fn held_mut<'a>(id: u64) -> Step<&'a mut Value> {
    // SAFETY: as in `held`.
    held_at(id).map(|p| unsafe { &mut *p })
}

/// The blocks of memory the program made and has not freed, each with the
/// layout it was made with: every machine of the program shares them.
fn blocks() -> std::sync::MutexGuard<'static, std::collections::BTreeMap<usize, std::alloc::Layout>> {
    static BLOCKS: std::sync::OnceLock<std::sync::Mutex<std::collections::BTreeMap<usize, std::alloc::Layout>>> =
        std::sync::OnceLock::new();
    BLOCKS.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// The blocks the program freed, by where they start, with their sizes, until
/// one made is where one was.
fn freed() -> std::sync::MutexGuard<'static, std::collections::BTreeMap<usize, usize>> {
    static FREED: std::sync::OnceLock<std::sync::Mutex<std::collections::BTreeMap<usize, usize>>> =
        std::sync::OnceLock::new();
    FREED.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// How many freed blocks are kept from the system, the last freed.
const QUARANTINED: usize = 4096;

/// The blocks the program freed most lately, not yet given back.
fn quarantine() -> std::sync::MutexGuard<'static, std::collections::VecDeque<(usize, std::alloc::Layout)>> {
    static HELD: std::sync::OnceLock<std::sync::Mutex<std::collections::VecDeque<(usize, std::alloc::Layout)>>> =
        std::sync::OnceLock::new();
    HELD.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// Whether none of the `n` bytes from `at` is in a block the program freed:
/// what its own reading, writing and copying by address are asked, as on the
/// Lean machines. (Memory C made is not known here, and is let be.)
fn live(at: usize, n: usize) -> Step<()> {
    let freed = freed();
    match freed.range(..at + n.max(1)).next_back() {
        Some((start, size)) if at < start + size => wrong(),
        _ => Ok(()),
    }
}

fn read_at(at: usize, bytes: usize) -> u128 {
    let mut out = [0u8; 16];
    let n = bytes.min(16);
    // SAFETY: none. The program said this address holds so many bytes.
    unsafe { std::ptr::copy_nonoverlapping(at as *const u8, out.as_mut_ptr(), n) };
    u128::from_le_bytes(out)
}

fn write_at(at: usize, bytes: usize, v: u128) {
    let n = bytes.min(16);
    // SAFETY: none. The program said this address has room for so many bytes.
    unsafe { std::ptr::copy_nonoverlapping(v.to_le_bytes().as_ptr(), at as *mut u8, n) };
}

/// Where C keeps a struct of a shape (`Syntax.cShape`) by the x86-64 System
/// V convention: in memory (`None`: more than sixteen bytes), or one register
/// for each eightbyte of it, `true` where that is a float one.
fn c_pieces(shape: i128) -> Option<Vec<bool>> {
    let s = shape as u64;
    let size = (s & 0xF_FFFF) as usize;
    let (ints, floats) = ((s >> 28) & 0xFFFF, (s >> 44) & 0xFFFF);
    if size == 0 || size > 16 {
        return None;
    }
    Some((0..size.div_ceil(8)).map(|j| (ints >> (8 * j)) & 0xFF == 0 && (floats >> (8 * j)) & 0xFF != 0).collect())
}

/// The eightbytes from `at`, so many.
fn eightbytes(at: usize, n: usize) -> Vec<u64> {
    // SAFETY: none. The program said this address holds so many bytes.
    (0..n).map(|j| unsafe { std::ptr::read_unaligned((at + 8 * j) as *const u64) }).collect()
}

/// What a struct C gives in two registers is read as, by its kinds.
#[repr(C)]
#[derive(Clone, Copy)]
struct TwoInts(u64, u64);
#[repr(C)]
#[derive(Clone, Copy)]
struct TwoFloats(f64, f64);
#[repr(C)]
#[derive(Clone, Copy)]
struct IntFloat(u64, f64);
#[repr(C)]
#[derive(Clone, Copy)]
struct FloatInt(f64, u64);

/// How many eightbytes may go on the stack: what is given past the
/// registers, and structs in memory.
const STACKED: usize = 16;

/// Call the C function whose name the first values spell, up to a zero; then
/// how many bits it gives (`Syntax.cStructKind`: a struct, whose shape and
/// address come first), and in base four where it takes each value: 0 a
/// whole number or an address, 1 a double, 2 a float, 3 a struct by value,
/// two values: its shape and the address of its bytes. Six whole numbers and
/// eight floats go in registers, the rest and structs in memory on the
/// stack, as the x86-64 System V convention says.
fn foreign_call(vs: &[Value]) -> Option<Value> {
    let ints: Vec<i128> = vs
        .iter()
        .map(|v| match v {
            Value::Int(n) => Some(*n),
            _ => None,
        })
        .collect::<Option<_>>()?;
    let end = ints.iter().position(|n| *n == 0)?;
    let mut name: Vec<u8> = ints[..end].iter().map(|n| *n as u8).collect();
    name.push(0);
    let width = *ints.get(end + 1)?;
    let mut classes = *ints.get(end + 2)?;
    let mut rest = &ints[end + 3..];
    let mut whole = [0usize; 6];
    let mut real = [0f64; 8];
    let mut stack: Vec<u64> = Vec::new();
    let (mut wholes, mut reals) = (0, 0);
    // (A struct C gives: its shape and where it goes; one in memory is
    // written there by C, which is told where first.)
    let mut given: Option<(Option<Vec<bool>>, usize)> = None;
    if width == 2000 {
        let (shape, at) = (*rest.first()?, *rest.get(1)? as usize);
        rest = &rest[2..];
        let pieces = c_pieces(shape);
        if pieces.is_none() {
            whole[0] = at;
            wholes = 1;
        }
        given = Some((pieces, at));
    }
    let mut i = 0;
    while i < rest.len() {
        let n = rest[i];
        let class = classes % 4;
        classes /= 4;
        i += 1;
        match class {
            0 => {
                if wholes < 6 {
                    whole[wholes] = n as usize;
                    wholes += 1;
                } else {
                    stack.push(n as u64);
                }
            }
            3 => {
                let at = *rest.get(i)? as usize;
                i += 1;
                let size = (n as u64 & 0xF_FFFF) as usize;
                match c_pieces(n) {
                    Some(pieces)
                        if wholes + pieces.iter().filter(|f| !**f).count() <= 6
                            && reals + pieces.iter().filter(|f| **f).count() <= 8 =>
                    {
                        for (f, v) in pieces.iter().zip(eightbytes(at, pieces.len())) {
                            if *f {
                                real[reals] = f64::from_bits(v);
                                reals += 1;
                            } else {
                                whole[wholes] = v as usize;
                                wholes += 1;
                            }
                        }
                    }
                    _ => stack.extend(eightbytes(at, size.div_ceil(8))),
                }
            }
            _ => {
                // A float is the low half of the place a double would be in.
                let bits = if class == 1 { n as u64 } else { u64::from(n as u32) };
                if reals < 8 {
                    real[reals] = f64::from_bits(bits);
                    reals += 1;
                } else {
                    stack.push(bits);
                }
            }
        }
    }
    if stack.len() > STACKED {
        eprintln!("a foreign function is given at most {STACKED} eightbytes past its registers on the Rust VM");
        return None;
    }
    // (Nothing on the stack: called as it was before structs went to C, a
    // variadic function's floats found where it looks for them.)
    let stacked = !stack.is_empty();
    stack.resize(STACKED, 0);
    // SAFETY: none beyond the name being found. The program said what the
    // function takes. Every place C could look for a value is given one:
    // a function reads only those it takes.
    let raw: u128 = unsafe {
        let mut f = dlsym(std::ptr::null_mut(), name.as_ptr());
        if f.is_null() {
            // What is not in the process yet may be in C's library of
            // mathematics, which a program names without saying so.
            let math = dlopen(b"libm.so.6\0".as_ptr(), 2);
            if !math.is_null() {
                f = dlsym(math, name.as_ptr());
            }
        }
        if f.is_null() {
            eprintln!("no foreign function `{}`", String::from_utf8_lossy(&name[..end]));
            return None;
        }
        let s = &stack;
        macro_rules! call {
            ($ret:ty) => {{
                if !stacked {
                    type G = extern "C" fn(usize, usize, usize, usize, usize, usize, f64, f64, f64, f64, f64, f64, f64, f64) -> $ret;
                    std::mem::transmute::<*mut u8, G>(f)(
                        whole[0], whole[1], whole[2], whole[3], whole[4], whole[5], real[0], real[1], real[2],
                        real[3], real[4], real[5], real[6], real[7],
                    )
                } else {
                type F = extern "C" fn(
                    usize, usize, usize, usize, usize, usize, f64, f64, f64, f64, f64, f64, f64, f64,
                    u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64,
                ) -> $ret;
                std::mem::transmute::<*mut u8, F>(f)(
                    whole[0], whole[1], whole[2], whole[3], whole[4], whole[5], real[0], real[1], real[2],
                    real[3], real[4], real[5], real[6], real[7], s[0], s[1], s[2], s[3], s[4], s[5], s[6],
                    s[7], s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15],
                )
                }
            }};
        }
        match (&given, width) {
            (Some((Some(pieces), at)), _) => {
                // (Each eightbyte from its register to its place.)
                let got: [u64; 2] = match pieces.as_slice() {
                    [false] => [call!(u64), 0],
                    [true] => [call!(f64).to_bits(), 0],
                    [false, false] => {
                        let r = call!(TwoInts);
                        [r.0, r.1]
                    }
                    [true, true] => {
                        let r = call!(TwoFloats);
                        [r.0.to_bits(), r.1.to_bits()]
                    }
                    [false, true] => {
                        let r = call!(IntFloat);
                        [r.0, r.1.to_bits()]
                    }
                    _ => {
                        let r = call!(FloatInt);
                        [r.0.to_bits(), r.1]
                    }
                };
                for (j, v) in got.iter().take(pieces.len()).enumerate() {
                    std::ptr::write_unaligned((at + 8 * j) as *mut u64, *v);
                }
                0
            }
            (Some((None, _)), _) => {
                call!(usize);
                0
            }
            (None, 1000) => u128::from(call!(f64).to_bits()),
            (None, 1001) => u128::from(call!(f32).to_bits()),
            _ => call!(usize) as u128,
        }
    };
    // What C wrote comes before what is written here next.
    // SAFETY: a null stream is every stream.
    unsafe { fflush(std::ptr::null_mut()) };
    Some(match width {
        0 | 2000 => unit(),
        1000 | 1001 => Value::Int(raw as i128),
        _ => Value::Int(sized(raw, width)),
    })
}

/// What C calls when it calls a callable of the program's: the callable, and
/// how many values it takes.
#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(dead_code))]
struct Callback {
    vm: *mut Vm,
    /// What a machine of another thread that calls it shares with `vm`.
    kin: Kin,
    callee: Value,
    arity: usize,
    /// The thread of the machine that made it: called from another, it runs
    /// on a machine of its own (a thread C started, `pthread_create`).
    owner: std::thread::ThreadId,
}

/// # Safety
/// Called by the code `callback` writes, while the machine `ctx` names is in
/// a foreign call.
#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(dead_code))]
unsafe extern "C" fn called_back(ctx: *const Callback, a: usize, b: usize, c: usize, d: usize, e: usize) -> u64 {
    let cb = &*ctx;
    let args = [a, b, c, d, e][..cb.arity].iter().map(|x| Value::Int(*x as i128)).collect();
    if std::thread::current().id() != cb.owner {
        // (A machine for this thread, sharing the program's cells; it is
        // counted while it runs, so that one waiting for a cell it fills
        // waits for it.)
        let mut own = sibling(&cb.kin);
        let result = own.call_back(cb.callee.clone(), args);
        let _ = own.out.flush();
        let Some(result) = result else {
            // (Said as native code says it, `rt3::glo3_wrong`; for `glorious
            // run`, by the compiler.)
            if std::env::var_os("GLORIOUS_RUN").is_none() {
                eprintln!("the program went wrong");
            }
            std::process::exit(2);
        };
        own.heap.ended();
        return match result {
            Value::Int(n) => n as u64,
            _ => 0,
        };
    }
    let vm = &mut *cb.vm;
    match vm.call_back(cb.callee.clone(), args) {
        Some(Value::Int(n)) => n as u64,
        Some(_) => 0,
        None => {
            // C cannot be told: there is nowhere to go on from.
            let _ = vm.out.flush();
            eprintln!("the program went wrong in a function C called");
            std::process::exit(2);
        }
    }
}

/// The address of code that C can call with up to five whole numbers, which
/// runs the callable with them and gives back the whole number it gives.
/// Neither the code nor the callable is ever let go of.
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn callback(_vm: &mut Vm, _callee: Value, _arity: usize) -> Step<usize> {
    // (The code written is x86-64 Linux's: elsewhere the VM makes none.)
    wrong()
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn callback(vm: &mut Vm, callee: Value, arity: usize) -> Step<usize> {
    extern "C" {
        fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    }
    let ctx = Box::into_raw(Box::new(Callback { kin: kin(vm), vm, callee, arity, owner: std::thread::current().id() }));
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
            return wrong();
        }
        std::ptr::copy_nonoverlapping(code.as_ptr(), page, code.len());
        Ok(page as usize)
    }
}

/// Cells more than one holder reaches (`heap_new`, `heap_take`,
/// `heap_put`): what the library's shared values and threads are kept in.
/// Every machine of the program has them, one machine for each thread of
/// the system's that runs the program: taking from an empty cell waits
/// while another machine may fill it, and goes wrong when none can.
pub struct Heap {
    cells: Mutex<HeapCells>,
    filled: Condvar,
}
struct HeapCells {
    cells: Vec<Option<Value>>,
    /// How many machines run, and the cell each one that waits waits for.
    machines: usize,
    waiting: Vec<usize>,
}

impl HeapCells {
    /// Whether every machine but the caller waits for a cell that is still
    /// empty: then none can fill one. (One whose cell has been filled is
    /// about to wake and go on.)
    fn stuck(&self) -> bool {
        let stuck = self.waiting.iter().filter(|&&at| self.cells.get(at).is_some_and(Option::is_none)).count();
        stuck + 1 >= self.machines
    }
}

impl Heap {
    fn new() -> Heap {
        Heap { cells: Mutex::new(HeapCells { cells: Vec::new(), machines: 1, waiting: Vec::new() }), filled: Condvar::new() }
    }
    fn lock(&self) -> std::sync::MutexGuard<'_, HeapCells> {
        self.cells.lock().unwrap_or_else(|e| e.into_inner())
    }
    fn make(&self, v: Value) -> usize {
        let mut h = self.lock();
        h.cells.push(Some(v));
        h.cells.len() - 1
    }
    fn take(&self, at: usize) -> Step<Value> {
        let mut h = self.lock();
        loop {
            match h.cells.get_mut(at) {
                None => return wrong(),
                Some(slot) => {
                    if let Some(v) = slot.take() {
                        drop(h);
                        self.filled.notify_all();
                        return Ok(v);
                    }
                }
            }
            // (Empty: another machine may fill it, unless every other
            // machine waits too.)
            if h.stuck() {
                return wrong();
            }
            h.waiting.push(at);
            h = self.filled.wait(h).unwrap_or_else(|e| e.into_inner());
            let me = h.waiting.iter().position(|&w| w == at).ok_or(Stop::Wrong)?;
            h.waiting.swap_remove(me);
        }
    }
    fn put(&self, at: usize, v: Value) -> Step<()> {
        let mut h = self.lock();
        let slot = h.cells.get_mut(at).ok_or(Stop::Wrong)?;
        *slot = Some(v);
        drop(h);
        self.filled.notify_all();
        Ok(())
    }
    /// A machine more, or one fewer: one that stops may be what the others
    /// wait for.
    fn started(&self) {
        self.lock().machines += 1;
    }
    fn ended(&self) {
        self.lock().machines -= 1;
        self.filled.notify_all();
    }
}

pub struct Vm {
    codes: Rc<Vec<Vec<Instr>>>,
    functions: usize,
    code: usize,
    pc: usize,
    locals: Vec<Value>,
    frames: Vec<Frame>,
    /// Captured continuations. A resumption is one-shot: resuming or
    /// cancelling it moves its frames out and leaves the entry empty.
    conts: Vec<Option<Vec<Frame>>>,
    /// How many label scopes and handlers have been put on the stack; the
    /// identity of the next one.
    labels: u64,
    /// Memory: a cell is live with a value, or has been freed.
    cells: Vec<Option<Value>>,
    input: VecDeque<String>,
    out: BufWriter<io::Stdout>,
    names: Rc<Vec<String>>,
    /// Lists of values no longer in use, emptied, to be used again.
    pool: Vec<Vec<Value>>,
    /// For each function whose closures say how they are destroyed, the
    /// function that destroys what one captured.
    /// Where each of the program's static blocks is.
    static_at: Rc<Vec<usize>>,
    drops: Rc<HashMap<usize, usize>>,
    /// The cells every machine of the program shares.
    heap: Rc<Heap>,
    /// The functions' names, shared with the other machines.
    shared_names: Rc<Vec<String>>,
    /// The characters of the line being written (host operation 21).
    line: String,
}

impl Vm {
    fn atom(&mut self, a: &Atom) -> Step<Value> {
        match a {
            Atom::Var(i) => self.locals.get(*i).cloned().ok_or(Stop::Wrong),
            Atom::Take(i) => match self.locals.get_mut(*i) {
                Some(slot) => Ok(std::mem::replace(slot, Value::Int(0))),
                None => wrong(),
            },
            Atom::Int(n) => Ok(Value::Int(*n)),
        }
    }

    fn atoms(&mut self, xs: &[Atom]) -> Step<Vec<Value>> {
        let mut out = self.spare(xs.len());
        for a in xs {
            out.push(self.atom(a)?);
        }
        Ok(out)
    }

    /// An empty list of values with room for `n`: one that an activation
    /// that ended had, if there is one, so that a call need not ask for
    /// memory.
    fn spare(&mut self, n: usize) -> Vec<Value> {
        match self.pool.pop() {
            Some(mut v) => {
                v.reserve(n);
                v
            }
            None => Vec::with_capacity(n.max(8)),
        }
    }

    /// The locals of an activation that has ended, kept for the next.
    fn recycle(&mut self, mut v: Vec<Value>) {
        v.clear();
        if self.pool.len() < 64 {
            self.pool.push(v);
        }
    }

    fn place(&self, pl: &Place) -> Step<Value> {
        let mut v = self.locals.get(pl.var).ok_or(Stop::Wrong)?;
        for &i in &pl.path {
            match v {
                Value::Data(d) => v = d.fields.get(i).ok_or(Stop::Wrong)?,
                _ => return wrong(),
            }
        }
        Ok(v.clone())
    }

    fn rhs(&mut self, r: &Rhs) -> Step<Value> {
        match r {
            Rhs::Atom(a) => self.atom(a),
            Rhs::Prim(p, args) => {
                let args = self.atoms(args)?;
                match p {
                    Prim::FixedGet | Prim::FixedSet => fixed_prim(*p, args),
                    Prim::FixedLen => match args.first() {
                        Some(Value::Data(d)) => Ok(Value::Int(d.fields.len() as i128)),
                        _ => wrong(),
                    },
                    // `[x; n]`: `n` of one value.
                    Prim::FixedOf => match args.as_slice() {
                        [x, Value::Int(n)] if *n >= 0 => Ok(data(FIXED_BASE + *n as u64, vec![x.clone(); *n as usize])),
                        _ => wrong(),
                    },
                    Prim::Cast => args.into_iter().next().ok_or(Stop::Wrong),
                    Prim::Conv(src, dst) => match args.as_slice() {
                        [Value::Int(a)] => conv(*a, *src, *dst).map(Value::Int).ok_or(Stop::Wrong),
                        _ => wrong(),
                    },
                    Prim::FloatAs(kind, src, dst) => match args.as_slice() {
                        [Value::Int(a)] => Ok(Value::Int(float_as(*kind, *src, *dst, *a))),
                        _ => wrong(),
                    },
                    _ => prim(*p, &args),
                }
            }
            Rhs::Construct(tag, args) => Ok(data(*tag, self.atoms(args)?)),
            Rhs::Place(pl) => self.place(pl),
            Rhs::Closure(func, caps) => {
                Ok(Value::Clo(Rc::new(Clo { func: *func, caps: self.atoms(caps)? })))
            }
        }
    }

    /// Enter a function: its locals are the arguments followed by the captures.
    fn call_fn(&mut self, func: usize, caps: &[Value], mut args: Vec<Value>) -> Step<()> {
        if func >= self.functions {
            return wrong();
        }
        args.extend_from_slice(caps);
        self.code = func;
        self.pc = 0;
        let ended = std::mem::replace(&mut self.locals, args);
        self.recycle(ended);
        Ok(())
    }

    /// Deliver a result to the top of the stack.
    fn deliver(&mut self, mut v: Value) -> Step<()> {
        loop {
            match self.frames.pop() {
                None => return Err(Stop::Halt(v)),
                Some(Frame::Ret { code, pc, mut locals }) => {
                    locals.push(v);
                    self.code = code;
                    self.pc = pc;
                    let ended = std::mem::replace(&mut self.locals, locals);
                    self.recycle(ended);
                    return Ok(());
                }
                Some(Frame::Handler { handler, .. }) => {
                    return self.call_fn(handler.ret, &handler.caps, vec![v]);
                }
                Some(Frame::Label(_)) => {}
                Some(Frame::Guard { func, caps }) => {
                    self.frames.push(Frame::Yield(v));
                    return self.call_fn(func, &caps, Vec::new());
                }
                Some(Frame::Cell(addr)) => self.release(addr),
                Some(Frame::Yield(w)) => v = w,
                Some(Frame::Exit { target, after }) => return self.leave(target, after),
                Some(Frame::Boundary) => return Err(Stop::Back(v)),
                Some(Frame::Block { pc, keep }) => {
                    self.locals.truncate(keep);
                    self.locals.push(v);
                    self.pc = pc;
                    return Ok(());
                }
                Some(Frame::Loop { id, handler, code, pc, keep }) => {
                    // (A round given back: the next, under the same handler.)
                    drop(v);
                    self.frames.push(Frame::Loop { id, handler, code, pc, keep });
                    self.locals.truncate(keep);
                    self.code = code;
                    self.pc = pc;
                    return Ok(());
                }
            }
        }
    }

    /// Leave for `target`, abandoning the frames on the way. Each cleanup among
    /// them runs in place, with everything below it still there; when it is
    /// done the exit goes on. Once the target is reached it is removed and
    /// `after` happens on what is below it.
    fn leave(&mut self, target: Target, after: After) -> Step<()> {
        loop {
            let frame = self.frames.pop().ok_or(Stop::Wrong)?;
            if frame.is_target(target) {
                return match after {
                    After::Yield(v) => self.deliver(v),
                    After::Invoke { func, caps, args } => self.call_fn(func, &caps, args),
                };
            }
            match frame {
                Frame::Guard { func, caps } => {
                    self.frames.push(Frame::Exit { target, after });
                    return self.call_fn(func, &caps, Vec::new());
                }
                Frame::Cell(addr) => self.release(addr),
                // An exit does not pass a foreign function.
                Frame::Boundary => return wrong(),
                _ => {}
            }
        }
    }

    /// Run a callable to its result while a foreign function waits for it:
    /// the activation that called the foreign function is set aside and
    /// taken up again as it was.
    fn call_back(&mut self, callee: Value, args: Vec<Value>) -> Option<Value> {
        let (code, pc) = (self.code, self.pc);
        let locals = std::mem::take(&mut self.locals);
        let depth = self.frames.len();
        self.frames.push(Frame::Boundary);
        let mut step = self.apply(callee, args);
        while step.is_ok() {
            step = self.step();
        }
        self.frames.truncate(depth);
        self.code = code;
        self.pc = pc;
        self.locals = locals;
        match step {
            Err(Stop::Back(v)) => Some(v),
            _ => None,
        }
    }

    /// The scope of a cell has ended: the cell is released.
    fn release(&mut self, addr: usize) {
        // (A cell of memory has an address: its block is freed.)
        if addr >= MEM_BASE {
            if let Some(layout) = blocks().remove(&addr) {
                // SAFETY: the block was made with this layout and is freed once.
                unsafe { std::alloc::dealloc(addr as *mut u8, layout) };
            }
        } else if let Some(cell) = self.cells.get_mut(addr) {
            *cell = None;
        }
    }

    /// A value written at an address, laid out so (`Glorious.Lay.write`).
    fn lay_write(&mut self, at: usize, l: &Lay, v: Value) -> Step<()> {
        match (l, v) {
            (Lay::Int(n, _), Value::Int(x)) => write_at(at, *n, x as u128),
            // (A reference seen as a whole number, `transmute`: its address.)
            (Lay::Int(n, _), Value::Ref(a, p)) if steps(&p).is_empty() => write_at(at, *n, a as u128),
            (Lay::Fields(_, fs), Value::Data(d)) => {
                if fs.len() != d.fields.len() {
                    return wrong();
                }
                for ((off, fl), fv) in fs.iter().zip(d.fields.iter()) {
                    self.lay_write(at + off, fl, fv.clone())?;
                }
            }
            (Lay::Tagged(cs), Value::Data(d)) => {
                let i = cs.iter().position(|(t, _)| *t == d.tag).ok_or(Stop::Wrong)?;
                write_at(at, 1, i as u128);
                let fs = &cs[i].1;
                if fs.len() != d.fields.len() {
                    return wrong();
                }
                for ((off, fl), fv) in fs.iter().zip(d.fields.iter()) {
                    self.lay_write(at + off, fl, fv.clone())?;
                }
            }
            (Lay::Addr, Value::Ref(a, p)) if steps(&p).is_empty() => write_at(at, 8, a as u128),
            // (An address made a reference, `transmute`: the address.)
            (Lay::Addr, Value::Int(a)) => write_at(at, 8, a as u128),
            // (A reference into a value the machine holds is held, its id
            // written with the top bit set.)
            (Lay::Addr, v) => write_at(at, 8, u128::from(HELD_REF | hold(v))),
            (l, v) if l.is_held() => write_at(at, 8, u128::from(hold(v))),
            (Lay::Nothing, _) => {}
            _ => return wrong(),
        }
        Ok(())
    }

    /// The value at an address, laid out so (`Glorious.Lay.read`).
    fn lay_read(&self, at: usize, l: &Lay) -> Step<Value> {
        Ok(match l {
            Lay::Int(n, signed) => {
                let width = (8 * n) as i128;
                Value::Int(sized(read_at(at, *n), if *signed { width } else { -width }))
            }
            Lay::Fields(tag, fs) => data(*tag, fs.iter().map(|(off, fl)| self.lay_read(at + off, fl)).collect::<Step<_>>()?),
            Lay::Tagged(cs) => {
                let (tag, fs) = cs.get(read_at(at, 1) as usize).ok_or(Stop::Wrong)?;
                data(*tag, fs.iter().map(|(off, fl)| self.lay_read(at + off, fl)).collect::<Step<_>>()?)
            }
            Lay::Addr => {
                let a = read_at(at, 8) as u64;
                if a & HELD_REF != 0 {
                    held(a & !HELD_REF)?.clone()
                } else {
                    Value::Ref(a as usize, None)
                }
            }
            Lay::Held | Lay::Boxed(_) | Lay::Callable => held(read_at(at, 8) as u64)?.clone(),
            Lay::Nothing => return wrong(),
        })
    }

    /// The address and layout a path of field numbers leads to from `at`, and
    /// at what the machine holds, the rest of the path.
    fn lay_path<'a, 'p>(&self, mut at: usize, mut l: &'a Lay, path: &'p [Value]) -> Step<(usize, &'a Lay, &'p [Value])> {
        for (k, step) in path.iter().enumerate() {
            if l.is_held() {
                return Ok((at, l, &path[k..]));
            }
            let Value::Int(i) = step else { return wrong() };
            let fs = match l {
                Lay::Fields(_, fs) => fs,
                Lay::Tagged(cs) => &cs.get(read_at(at, 1) as usize).ok_or(Stop::Wrong)?.1,
                _ => return wrong(),
            };
            let (off, fl) = fs.get(usize::try_from(*i).map_err(|_| Stop::Wrong)?).ok_or(Stop::Wrong)?;
            at += off;
            l = fl;
        }
        Ok((at, l, &[]))
    }

    /// Apply a callee: enter a function, resume a continuation, or leave a label scope.
    fn apply(&mut self, callee: Value, mut args: Vec<Value>) -> Step<()> {
        match callee {
            Value::Clo(c) => self.call_fn(c.func, &c.caps, args),
            Value::Cont(id) => {
                if args.len() != 1 {
                    return wrong();
                }
                let segment = self.conts.get_mut(id).and_then(Option::take).ok_or(Stop::Wrong)?;
                self.frames.extend(segment);
                self.deliver(args.pop().unwrap())
            }
            Value::Label(id) => {
                if args.len() != 1 {
                    return wrong();
                }
                if !self.frames.iter().any(|f| f.is_target(Target::Label(id))) {
                    return wrong();
                }
                self.leave(Target::Label(id), After::Yield(args.pop().unwrap()))
            }
            _ => wrong(),
        }
    }

    /// The nearest handler with an arm for `op`: its position, its identity,
    /// the handler, the arm.
    fn find_handler(&self, op: u64) -> Step<(usize, u64, Rc<Handler>, usize)> {
        for (at, frame) in self.frames.iter().enumerate().rev() {
            // An effect does not pass a foreign function.
            if matches!(frame, Frame::Boundary) {
                break;
            }
            if let Frame::Handler { id, handler } | Frame::Loop { id, handler, .. } = frame {
                if let Some(&(_, arm)) = handler.ops.iter().find(|(o, _)| *o == op) {
                    return Ok((at, *id, Rc::clone(handler), arm));
                }
            }
        }
        wrong()
    }

    /// A live cell, or nothing if the address is unknown or freed.
    fn cell(&mut self, addr: usize) -> Step<&mut Option<Value>> {
        match self.cells.get_mut(addr) {
            Some(cell) if cell.is_some() => Ok(cell),
            _ => wrong(),
        }
    }

    fn mem(&mut self, op: MemOp, mut args: Vec<Value>) -> Step<Value> {
        // Where the program is not laid out, a value in memory is one the
        // machine holds, in a place of 8 bytes: what a size, an alignment
        // and a place in memory are then.
        let op = match (op, args.as_slice()) {
            (MemOp::SizeOf | MemOp::AlignOf, [_]) => return Ok(Value::Int(8)),
            (MemOp::Deref, [_, Value::Int(at), _]) => {
                return Ok(Value::Ref(usize::try_from(*at).map_err(|_| Stop::Wrong)?, None));
            }
            (op @ (MemOp::Load | MemOp::Store | MemOp::Swap | MemOp::Tag | MemOp::Focus), [Value::Ref(a, _), ..])
                if *a >= self.cells.len() =>
            {
                let held = Rc::new(Lay::Held);
                match op {
                    MemOp::Load => MemOp::LoadL(held),
                    MemOp::Store => MemOp::StoreL(held),
                    MemOp::Swap => MemOp::SwapL(held),
                    MemOp::Tag => MemOp::TagL(held),
                    _ => MemOp::FocusL(held),
                }
            }
            (op, _) => op,
        };
        let storing = matches!(op, MemOp::StoreL(_));
        // (An address seen as a whole number, `transmute`, is the reference.)
        if let (MemOp::LoadL(_) | MemOp::StoreL(_) | MemOp::SwapL(_) | MemOp::TagL(_) | MemOp::FocusL(_), Some(Value::Int(a))) =
            (&op, args.first())
        {
            let a = usize::try_from(*a).map_err(|_| Stop::Wrong)?;
            args[0] = Value::Ref(a, None);
        }
        match (op, args.as_mut_slice()) {
            (MemOp::AtomicL(k, l), args) => par::atomic(k, &l, args),
            (MemOp::AddressOf, [Value::Ref(a, p), Value::Int(tag)]) if steps(p).is_empty() => {
                Ok(data(u64::try_from(*tag).map_err(|_| Stop::Wrong)?, vec![Value::Int(*a as i128)]))
            }
            (MemOp::StaticAt, [Value::Int(i)]) => {
                let at = self.static_at.get(usize::try_from(*i).map_err(|_| Stop::Wrong)?).ok_or(Stop::Wrong)?;
                Ok(Value::Int(*at as i128))
            }
            // A reference into a value the machine holds: the address of its
            // id, and a path into it.
            (MemOp::LoadL(_), [Value::Ref(a, p)]) if !steps(p).is_empty() => {
                let v = held(read_at(*a, 8) as u64)?;
                Ok(part(v, steps(p))?.clone())
            }
            (MemOp::StoreL(_) | MemOp::SwapL(_), [Value::Ref(a, p), _]) if !steps(p).is_empty() => {
                let (addr, p) = (*a, p.clone());
                let new = args.pop().ok_or(Stop::Wrong)?;
                let v = held_mut(read_at(addr, 8) as u64)?;
                let old = std::mem::replace(part_mut(v, steps(&p))?, new);
                Ok(if storing { unit() } else { old })
            }
            (MemOp::TagL(_), [Value::Ref(a, p), path @ ..]) if !steps(p).is_empty() => {
                let v = held(read_at(*a, 8) as u64)?;
                Ok(tag_at(part(v, steps(p))?, path))
            }
            (MemOp::FocusL(l), [Value::Ref(a, p), rest @ ..])
                if !steps(p).is_empty() || l.is_held() =>
            {
                let step = match rest {
                    [Value::Int(i)] if *i >= 0 => (0, usize::try_from(*i).unwrap_or(usize::MAX)),
                    [Value::Int(i), Value::Int(built)] if *i >= 0 && *built >= -1 => {
                        ((*built + 1) as u64, usize::try_from(*i).unwrap_or(usize::MAX))
                    }
                    _ => return wrong(),
                };
                let mut path = steps(p).to_vec();
                path.push(step);
                Ok(Value::Ref(*a, Some(path.into())))
            }
            (MemOp::LoadL(l), [Value::Ref(a, _)]) => self.lay_read(*a, &l),
            (MemOp::StoreL(l), [Value::Ref(a, _), v]) => {
                let (a, v) = (*a, v.clone());
                self.lay_write(a, &l, v)?;
                Ok(unit())
            }
            (MemOp::SwapL(l), [Value::Ref(a, _), v]) => {
                let (a, v) = (*a, v.clone());
                let old = self.lay_read(a, &l)?;
                self.lay_write(a, &l, v)?;
                Ok(old)
            }
            (MemOp::TagL(l), [Value::Ref(a, _), path @ ..]) => {
                let (at, l2, rest) = self.lay_path(*a, &l, path)?;
                if l2.is_held() {
                    let v = held(read_at(at, 8) as u64)?;
                    return Ok(tag_at(v, rest));
                }
                Ok(Value::Int(match l2 {
                    Lay::Fields(tag, _) => *tag as i128,
                    Lay::Tagged(cs) => cs.get(read_at(at, 1) as usize).map(|c| c.0 as i128).unwrap_or(-1),
                    _ => -1,
                }))
            }
            (MemOp::FocusL(l), [Value::Ref(a, _), Value::Int(i), Value::Int(-1)]) => match &*l {
                Lay::Fields(_, fs) => {
                    let (off, _) = fs.get(usize::try_from(*i).map_err(|_| Stop::Wrong)?).ok_or(Stop::Wrong)?;
                    Ok(Value::Ref(*a + off, None))
                }
                _ => wrong(),
            },
            (MemOp::FocusL(l), [Value::Ref(a, _), Value::Int(i)]) => match &*l {
                Lay::Fields(_, fs) => {
                    let (off, _) = fs.get(usize::try_from(*i).map_err(|_| Stop::Wrong)?).ok_or(Stop::Wrong)?;
                    Ok(Value::Ref(*a + off, None))
                }
                _ => wrong(),
            },
            (MemOp::FocusL(l), [Value::Ref(a, _), Value::Int(i), Value::Int(built)]) => match &*l {
                Lay::Tagged(cs) => {
                    let fs = &cs.iter().find(|c| c.0 as i128 == *built).ok_or(Stop::Wrong)?.1;
                    let (off, _) = fs.get(usize::try_from(*i).map_err(|_| Stop::Wrong)?).ok_or(Stop::Wrong)?;
                    Ok(Value::Ref(*a + off, None))
                }
                _ => wrong(),
            },
            // Memory by address: a block made, zeroed; one freed; bits read
            // and written; bytes copied.
            (MemOp::Alloc, [Value::Int(size), Value::Int(align)]) => {
                let layout = std::alloc::Layout::from_size_align((*size as usize).max(1), *align as usize)
                    .map_err(|_| Stop::Wrong)?;
                // SAFETY: the layout's size is not zero.
                let at = unsafe { std::alloc::alloc_zeroed(layout) };
                if at.is_null() {
                    return wrong();
                }
                let start = at as usize;
                let mut freed = freed();
                let over: Vec<usize> = freed
                    .range(..start + layout.size())
                    .filter(|(s, n)| start < *s + *n)
                    .map(|(s, _)| *s)
                    .collect();
                for s in over {
                    freed.remove(&s);
                }
                blocks().insert(start, layout);
                Ok(Value::Int(start as i128))
            }
            (MemOp::Free, [Value::Int(at)]) => {
                let layout = blocks().remove(&(*at as usize)).ok_or(Stop::Wrong)?;
                freed().insert(*at as usize, layout.size());
                // Kept a while before it is given back, so that what C makes
                // is not where a block the program freed was: a use of that
                // block after it was freed is still seen as one.
                let mut held = quarantine();
                held.push_back((*at as usize, layout));
                if held.len() > QUARANTINED {
                    if let Some((start, layout)) = held.pop_front() {
                        freed().remove(&start);
                        // SAFETY: the block was made with this layout and is freed once.
                        unsafe { std::alloc::dealloc(start as *mut u8, layout) };
                    }
                }
                Ok(unit())
            }
            (MemOp::ReadBits, [Value::Int(at), Value::Int(width)]) => {
                let n = width.unsigned_abs() as usize / 8;
                live(*at as usize, n)?;
                Ok(Value::Int(sized(read_at(*at as usize, n), *width)))
            }
            (MemOp::WriteBits, [Value::Int(at), Value::Int(width), Value::Int(v)]) => {
                let n = width.unsigned_abs() as usize / 8;
                live(*at as usize, n)?;
                write_at(*at as usize, n, *v as u128);
                Ok(unit())
            }
            // (The address the pointer holds moved, wrapping.)
            (MemOp::Offset, [Value::Data(d), Value::Int(n)]) => match d.fields.as_slice() {
                [Value::Int(a)] => Ok(data(d.tag, vec![Value::Int((*a as u64).wrapping_add(*n as u64) as i128)])),
                _ => wrong(),
            },
            // (Another block, what fits copied, the old freed.)
            (MemOp::Realloc, [Value::Int(at), Value::Int(size), Value::Int(align)]) => {
                let (at, size, align) = (*at, *size, *align);
                let old = blocks().get(&(at as usize)).ok_or(Stop::Wrong)?.size();
                let to = self.mem(MemOp::Alloc, vec![Value::Int(size), Value::Int(align)])?;
                let Value::Int(t) = to else { return wrong() };
                let n = (old as i128).min(size);
                self.mem(MemOp::Copy, vec![Value::Int(t), Value::Int(at), Value::Int(n)])?;
                self.mem(MemOp::Free, vec![Value::Int(at)])?;
                Ok(Value::Int(t))
            }
            (MemOp::AllocUnset, [Value::Int(size), Value::Int(align)]) => {
                let (size, align) = (*size, *align);
                self.mem(MemOp::Alloc, vec![Value::Int(size), Value::Int(align)])
            }
            (MemOp::ReallocUnset, [Value::Int(at), Value::Int(size), Value::Int(align)]) => {
                let (at, size, align) = (*at, *size, *align);
                self.mem(MemOp::Realloc, vec![Value::Int(at), Value::Int(size), Value::Int(align)])
            }
            (MemOp::Differ, [Value::Int(a), Value::Int(b), Value::Int(n)]) => {
                live(*a as usize, *n as usize)?;
                live(*b as usize, *n as usize)?;
                // SAFETY: none. The program said both places hold so many bytes.
                let same = unsafe {
                    std::slice::from_raw_parts(*a as usize as *const u8, *n as usize)
                        == std::slice::from_raw_parts(*b as usize as *const u8, *n as usize)
                };
                Ok(Value::Int(i128::from(!same)))
            }
            (MemOp::Copy, [Value::Int(to), Value::Int(from), Value::Int(n)]) => {
                live(*to as usize, *n as usize)?;
                live(*from as usize, *n as usize)?;
                // SAFETY: none. The program said both places hold so many bytes.
                unsafe { std::ptr::copy(*from as usize as *const u8, *to as usize as *mut u8, *n as usize) };
                Ok(unit())
            }
            (MemOp::Load, [Value::Ref(a, p)]) => {
                let (addr, p) = (*a, p.clone());
                let whole = self.cell(addr)?.as_ref().ok_or(Stop::Wrong)?;
                Ok(part(whole, steps(&p))?.clone())
            }
            (MemOp::Store, [Value::Ref(a, p), _]) => {
                let (addr, p) = (*a, p.clone());
                let new = args.pop().ok_or(Stop::Wrong)?;
                let whole = self.cell(addr)?.as_mut().ok_or(Stop::Wrong)?;
                *part_mut(whole, steps(&p))? = new;
                Ok(unit())
            }
            (MemOp::Swap, [Value::Ref(a, p), _]) => {
                // The old value is moved out, not copied.
                let (addr, p) = (*a, p.clone());
                let new = args.pop().ok_or(Stop::Wrong)?;
                let whole = self.cell(addr)?.as_mut().ok_or(Stop::Wrong)?;
                Ok(std::mem::replace(part_mut(whole, steps(&p))?, new))
            }
            (MemOp::Focus, [Value::Ref(a, p), Value::Int(i)]) => {
                if *i < 0 {
                    return wrong();
                }
                let i = usize::try_from(*i).unwrap_or(usize::MAX);
                let mut path = steps(p).to_vec();
                path.push((0, i));
                Ok(Value::Ref(*a, Some(path.into())))
            }
            // A field of one of a type's several constructors: the step
            // says which, and leads nowhere in a value built by another.
            (MemOp::Focus, [Value::Ref(a, p), Value::Int(i), Value::Int(built)]) => {
                // (`-1`: a place in a `[T; N]`, as in an array.)
                if *i < 0 || *built < -1 {
                    return wrong();
                }
                let i = usize::try_from(*i).unwrap_or(usize::MAX);
                let mut path = steps(p).to_vec();
                path.push(((*built + 1) as u64, i));
                Ok(Value::Ref(*a, Some(path.into())))
            }
            (MemOp::Tag, [Value::Ref(a, p), ..]) => {
                // Which constructor built what the reference is to, or the
                // field a path of field numbers leads to; -1 where it leads
                // nowhere.
                let (addr, p) = (*a, p.clone());
                let path: Vec<Value> = args.drain(1..).collect();
                let whole = self.cell(addr)?.as_ref().ok_or(Stop::Wrong)?;
                Ok(tag_at(part(whole, steps(&p))?, &path))
            }
            _ => wrong(),
        }
    }

    fn push_ret(&mut self) {
        let locals = std::mem::take(&mut self.locals);
        self.frames.push(Frame::Ret { code: self.code, pc: self.pc + 1, locals });
    }

    fn step(&mut self) -> Step<()> {
        // The code outlives the step: nothing a step does lets go of it.
        let codes: &Vec<Vec<Instr>> = unsafe { &*Rc::as_ptr(&self.codes) };
        let instr = codes[self.code].get(self.pc).ok_or(Stop::Wrong)?;
        match instr {
            Instr::Op(r) => {
                let v = self.rhs(r)?;
                self.locals.push(v);
                self.pc += 1;
                Ok(())
            }
            Instr::Call(f, args) => {
                let callee = self.atom(f)?;
                let args = self.atoms(args)?;
                self.push_ret();
                self.apply(callee, args)
            }
            Instr::Tail(f, args) => {
                let callee = self.atom(f)?;
                let args = self.atoms(args)?;
                self.apply(callee, args)
            }
            Instr::CallFn(f, given) => {
                let given = self.atoms(given)?;
                self.push_ret();
                self.call_fn(*f, &[], given)
            }
            Instr::TailFn(f, given) => {
                let given = self.atoms(given)?;
                self.call_fn(*f, &[], given)
            }
            Instr::Stuck => wrong(),
            Instr::Block(skip) => {
                self.frames.push(Frame::Block { pc: self.pc + 1 + skip, keep: self.locals.len() });
                self.pc += 1;
                Ok(())
            }
            Instr::Repeat { ret, ops, caps, skip } => {
                let caps = self.atoms(caps)?;
                let handler = Rc::new(Handler { ret: *ret, ops: ops.clone(), caps });
                let id = self.labels;
                self.labels += 1;
                // (Where what an arm gives is given back from: these locals
                // as they are, kept.)
                self.frames.push(Frame::Ret { code: self.code, pc: self.pc + 1 + skip, locals: self.locals.clone() });
                self.frames.push(Frame::Loop { id, handler, code: self.code, pc: self.pc + 1, keep: self.locals.len() });
                self.pc += 1;
                Ok(())
            }
            Instr::Restart(args, caps) => {
                let vals = self.atoms(args)?;
                let n = vals.len();
                let keep = n + caps;
                // (The captures stay where they are, after what it is given.)
                for (i, v) in vals.into_iter().enumerate() {
                    self.locals[i] = v;
                }
                self.locals.truncate(keep);
                self.pc = 0;
                Ok(())
            }
            Instr::Ret(a) => {
                let v = self.atom(a)?;
                self.deliver(v)
            }
            Instr::Handle { ret, ops, caps, thunk, tail } => {
                let caps = self.atoms(caps)?;
                let callee = self.atom(thunk)?;
                if !matches!(callee, Value::Clo(_)) {
                    return wrong();
                }
                if !tail {
                    self.push_ret();
                }
                let handler = Rc::new(Handler { ret: *ret, ops: ops.clone(), caps });
                let id = self.labels;
                self.labels += 1;
                self.frames.push(Frame::Handler { id, handler });
                self.apply(callee, Vec::new())
            }
            Instr::Raise(op, args) => {
                let args = self.atoms(args)?;
                let (_, id, handler, arm) = self.find_handler(*op)?;
                // The arm runs once the abandoned frames are cleaned up, and
                // outside the handler.
                let after = After::Invoke { func: arm, caps: handler.caps.clone(), args };
                self.leave(Target::Handler(id), after)
            }
            Instr::Perform(op, args) => {
                let mut args = self.atoms(args)?;
                let (at, _, handler, arm) = self.find_handler(*op)?;
                // The continuation runs from the handler up to the performer.
                let mut segment = self.frames.split_off(at);
                let locals = std::mem::take(&mut self.locals);
                segment.push(Frame::Ret { code: self.code, pc: self.pc + 1, locals });
                args.push(Value::Cont(self.conts.len()));
                self.conts.push(Some(segment));
                self.call_fn(arm, &handler.caps, args)
            }
            Instr::Label { thunk, tail } => {
                // Any callable taking one value will do; `apply` rejects the rest.
                let callee = self.atom(thunk)?;
                if !tail {
                    self.push_ret();
                }
                let id = self.labels;
                self.labels += 1;
                self.frames.push(Frame::Label(id));
                self.apply(callee, vec![Value::Label(id)])
            }
            Instr::Guard { cleanup, thunk, tail } => {
                let Value::Clo(c) = self.atom(cleanup)? else {
                    return wrong();
                };
                let callee = self.atom(thunk)?;
                if !matches!(callee, Value::Clo(_)) {
                    return wrong();
                }
                if !tail {
                    self.push_ret();
                }
                self.frames.push(Frame::Guard { func: c.func, caps: c.caps.clone() });
                self.apply(callee, Vec::new())
            }
            Instr::Cell { init, thunk, tail, lay } => {
                let value = self.atom(init)?;
                // Any callable taking one value will do; `apply` rejects the rest.
                let callee = self.atom(thunk)?;
                if !tail {
                    self.push_ret();
                }
                let addr = match lay {
                    // A cell of memory: its value's bytes in a block of its own.
                    Some(l) => {
                        let layout = std::alloc::Layout::from_size_align(l.size.max(1), l.align.max(1))
                            .map_err(|_| Stop::Wrong)?;
                        // SAFETY: the layout's size is not zero.
                        let at = unsafe { std::alloc::alloc_zeroed(layout) } as usize;
                        if at == 0 {
                            return wrong();
                        }
                        blocks().insert(at, layout);
                        let l = l.clone();
                        self.lay_write(at, &l.lay, value)?;
                        at
                    }
                    None => {
                        let addr = self.cells.len();
                        self.cells.push(Some(value));
                        addr
                    }
                };
                self.frames.push(Frame::Cell(addr));
                self.apply(callee, vec![Value::Ref(addr, None)])
            }
            Instr::Lend { r, thunk, pre, post, .. } => {
                let Value::Ref(addr, path) = self.atom(r)? else {
                    return wrong();
                };
                // A call, with the borrow between the other arguments.
                let callee = self.atom(thunk)?;
                let mut args = self.atoms(pre)?;
                args.push(Value::Ref(addr, path));
                args.extend(self.atoms(post)?);
                self.push_ret();
                // A borrow has an identity, as a label has. Nothing here looks
                // at it, but it is taken from the same counter. The scope of
                // the borrow is a frame only in Core, where it is what the
                // proof about borrows reads; here it would do nothing.
                self.labels += 1;
                self.apply(callee, args)
            }
            Instr::Cancel(k) => {
                let id = match self.atom(k)? {
                    Value::Cont(id) => id,
                    // A closure of a function that says how it is destroyed
                    // gives what it captured to the function that does so,
                    // as a call whose result is the result of `cancel`.
                    Value::Clo(c) if self.drops.contains_key(&c.func) => {
                        let d = self.drops[&c.func];
                        let caps = c.caps.to_vec();
                        self.push_ret();
                        return self.call_fn(d, &[], caps);
                    }
                    // Giving up any other function or a label needs nothing done.
                    Value::Clo(_) | Value::Label(_) => {
                        self.locals.push(unit());
                        self.pc += 1;
                        return Ok(());
                    }
                    _ => return wrong(),
                };
                let segment = self.conts.get_mut(id).and_then(Option::take).ok_or(Stop::Wrong)?;
                // The captured computation is put back inside a fresh label
                // scope and that scope is left at once, so that its cleanups
                // run. Whatever it might still deliver is discarded.
                let scope = self.labels;
                self.labels += 1;
                self.push_ret();
                self.frames.push(Frame::Label(scope));
                self.frames.push(Frame::Yield(unit()));
                self.frames.extend(segment);
                self.leave(Target::Label(scope), After::Yield(unit()))
            }
            Instr::Host(id, args) => {
                let args = self.atoms(args)?;
                let result = match (*id, args.as_slice()) {
                    (0, [v]) => {
                        let line = show(&self.names, v);
                        writeln!(self.out, "{line}").expect("cannot write to standard output");
                        unit()
                    }
                    (1, []) => match next_number(&mut self.input) {
                        Some(n) => data(0, vec![Value::Int(1), Value::Int(i128::from(n))]),
                        None => data(0, vec![Value::Int(0), Value::Int(0)]),
                    },
                    // What is unsafe. The proved machines give these no meaning.
                    (2, vs) => {
                        // What C writes comes after what was written here.
                        self.out.flush().expect("cannot write to standard output");
                        foreign_call(vs).ok_or(Stop::Wrong)?
                    }
                    // An address C can call, which runs a callable of so
                    // many whole numbers that gives one.
                    // (Of an `extern "C" fn` that takes or gives a float or
                    // a struct by value: its bridge is built natively alone,
                    // and C cannot be given one here, `Elab`.)
                    (5, [_, Value::Int(99)]) => {
                        let _ = self.out.flush();
                        eprintln!(
                            "an `extern \"C\" fn` that takes or gives a float or a struct by value is given to C natively alone: build the program with `glorious native`"
                        );
                        return Err(Stop::Wrong);
                    }
                    (5, [callee, Value::Int(arity)]) if (0..=5).contains(arity) => {
                        Value::Int(callback(self, callee.clone(), *arity as usize)? as i128)
                    }
                    // The cells every machine shares.
                    (6, [v, _]) => Value::Int(self.heap.make(v.clone()) as i128),
                    (7, [Value::Int(at), _]) => {
                        let at = usize::try_from(*at).map_err(|_| Stop::Wrong)?;
                        // (Waiting, what this machine wrote is seen first.)
                        self.out.flush().expect("cannot write to standard output");
                        self.heap.take(at)?
                    }
                    (8, [Value::Int(at), v, _]) => {
                        let at = usize::try_from(*at).map_err(|_| Stop::Wrong)?;
                        self.heap.put(at, v.clone())?;
                        unit()
                    }
                    // A machine is to start, for a thread the program is
                    // about to have C start: counted from now, so that one
                    // waiting for what it will fill waits for it.
                    (10, []) => {
                        self.heap.started();
                        unit()
                    }
                    // `transmute`: the value as it is.
                    (14, [v]) => v.clone(),
                    // A character put at the end of the line being written;
                    // the line ended, written.
                    (21, [Value::Int(code)]) => {
                        self.line.push(u32::try_from(*code).ok().and_then(char::from_u32).unwrap_or('\u{FFFD}'));
                        unit()
                    }
                    (22, []) => {
                        let line = std::mem::take(&mut self.line);
                        writeln!(self.out, "{line}").expect("cannot write to standard output");
                        unit()
                    }
                    // The name of the function a callable is of, and the
                    // callable back.
                    // (The character at a place of it, `-1` past its end.)
                    (9, [v, Value::Int(i)]) => {
                        let name = match v {
                            Value::Clo(c) => self.shared_names.get(c.func).cloned().unwrap_or_default(),
                            _ => String::new(),
                        };
                        let code = if *i >= 0 { name.chars().nth(*i as usize).map(|c| c as i128).unwrap_or(-1) } else { -1 };
                        data(0, vec![Value::Int(code), v.clone()])
                    }
                    // A thread of the system's, with a machine of its own
                    // that shares the program's memory and cells: it calls
                    // the callable once.
                    (35, [callee, Value::Int(stack)]) => {
                        let mut own = sibling(&kin(self));
                        let callee = callee.clone();
                        // (What was written before it starts is seen first.)
                        self.out.flush().expect("cannot write to standard output");
                        let id = par::start_thread(*stack, 256 << 20, move || {
                            let result = own.call_back(callee, Vec::new());
                            let _ = own.out.flush();
                            match result {
                                Some(Value::Int(n)) => n as i64,
                                Some(_) => 0,
                                None => {
                                    if std::env::var_os("GLORIOUS_RUN").is_none() {
                                        eprintln!("the program went wrong");
                                    }
                                    std::process::exit(2)
                                }
                            }
                        })
                        .ok_or(Stop::Wrong)?;
                        Value::Int(i128::from(id))
                    }
                    (36, [Value::Int(id)]) => {
                        self.out.flush().expect("cannot write to standard output");
                        Value::Int(i128::from(par::join_thread(*id).ok_or(Stop::Wrong)?))
                    }
                    (37, []) => Value::Int(i128::from(par::parallelism())),
                    (38, []) => Value::Int(i128::from(par::thread_number())),
                    (39, []) => {
                        std::thread::yield_now();
                        unit()
                    }
                    // The pool's tasks, called here in turn: a join's
                    // first, then its second; a scope's when it is waited
                    // for, in the order given (those they give it too).
                    (40, [a, b]) => {
                        let b = b.clone();
                        self.call_back(a.clone(), Vec::new()).ok_or(Stop::Wrong)?;
                        self.call_back(b, Vec::new()).ok_or(Stop::Wrong)?;
                        unit()
                    }
                    (41, [Value::Int(scope), task]) => {
                        par::scope_push(usize::try_from(*scope).map_err(|_| Stop::Wrong)?, task.clone());
                        unit()
                    }
                    (42, [Value::Int(scope)]) => {
                        let scope = usize::try_from(*scope).map_err(|_| Stop::Wrong)?;
                        while let Some(task) = par::scope_pop(scope) {
                            self.call_back(task, Vec::new()).ok_or(Stop::Wrong)?;
                        }
                        unit()
                    }
                    _ => return wrong(),
                };
                self.locals.push(result);
                self.pc += 1;
                Ok(())
            }
            Instr::TestCtor(pl, tag, arity, fail) => {
                let holds = match self.place(pl)? {
                    Value::Data(d) => d.tag == *tag && d.fields.len() == *arity,
                    _ => false,
                };
                self.pc = if holds { self.pc + 1 } else { *fail };
                Ok(())
            }
            Instr::TestInt(pl, n, fail) => {
                let holds = matches!(self.place(pl)?, Value::Int(m) if m == *n);
                self.pc = if holds { self.pc + 1 } else { *fail };
                Ok(())
            }
            Instr::Mem(op, args) => {
                let args = self.atoms(args)?;
                let result = self.mem(op.clone(), args)?;
                self.locals.push(result);
                self.pc += 1;
                Ok(())
            }
        }
    }
}

/// Intrinsics. An integer is held in 128 bits. The arithmetic of `Int` is
/// kept to 64; the wide and the unsigned operations to 128.
/// The fields of a value made of fields, to change: the value's own if
/// nothing else holds it, else a copy.
fn fields_of(d: Rc<Data>) -> (u64, Vec<Value>) {
    match Rc::try_unwrap(d) {
        Ok(d) => (d.tag, d.fields),
        Err(d) => (d.tag, d.fields.clone()),
    }
}

/// The intrinsics of `[T; N]`: a value made of fields, read and changed at
/// a place.
fn fixed_prim(p: Prim, args: Vec<Value>) -> Step<Value> {
    let mut args = args.into_iter();
    let Some(Value::Data(d)) = args.next() else {
        return wrong();
    };
    match (p, args.next(), args.next()) {
        (Prim::FixedGet, Some(Value::Int(i)), None) => {
            usize::try_from(i).ok().and_then(|i| d.fields.get(i).cloned()).ok_or(Stop::Wrong)
        }
        (Prim::FixedSet, Some(Value::Int(i)), Some(v)) => {
            let i = usize::try_from(i).ok().filter(|i| *i < d.fields.len()).ok_or(Stop::Wrong)?;
            let (tag, mut fields) = fields_of(d);
            fields[i] = v;
            Ok(data(tag, fields))
        }
        _ => wrong(),
    }
}

/// A whole number of a type `w` bits wide (with a sign if positive) that
/// `r` is, if it fits.
fn fit_to(r: i128, w: i128) -> Option<i128> {
    if w == 128 {
        Some(r)
    } else if w == 0 {
        // (Not said: a program not checked, whose whole numbers are `i64`s.)
        fits(r, 64).then_some(r)
    } else if w == -128 {
        // (Held as the same bits with a sign: any bits fit.)
        Some(r)
    } else {
        fits(r, w).then_some(r)
    }
}

/// `a`, of a type `src` bits wide, as one `dst` wide, if it fits.
fn conv(a: i128, src: i128, dst: i128) -> Option<i128> {
    if src == -128 {
        let u = a as u128;
        if dst == -128 {
            Some(a)
        } else if u > i128::MAX as u128 {
            None
        } else {
            fit_to(u as i128, dst)
        }
    } else if dst == -128 {
        (a >= 0).then_some(a)
    } else {
        fit_to(a, dst)
    }
}

/// `x as T` where either is a float, as Rust's `as` converts
/// (`Glorious.Prim.floatAs`): `kind` 0, a whole number of `src` bits as the
/// nearest float of `dst` bits; 1, a float as a whole number, what is after
/// its point dropped, saturating at the type's bounds, 0 of a NaN; 2, a
/// float as the other. A float's width is 64 of `f64`, -32 of `f32`, held
/// as its bits (an `f32`'s without a sign); a width not said, 0, is 64.
fn float_as(kind: u64, src: i128, dst: i128, a: i128) -> i128 {
    let (src, dst) = (if src == 0 { 64 } else { src }, if dst == 0 { 64 } else { dst });
    let of_float = |w: i128, x: i128| if w == 64 { float(x) } else { f64::from(f32::from_bits(x as u32)) };
    match kind {
        0 => {
            if dst == 64 {
                bits(if src == -128 { (a as u128) as f64 } else { a as f64 })
            } else {
                let f = if src == -128 { (a as u128) as f32 } else { a as f32 };
                i128::from(f.to_bits())
            }
        }
        1 => {
            let x = of_float(src, a);
            match dst {
                8 => i128::from(x as i8),
                16 => i128::from(x as i16),
                32 => i128::from(x as i32),
                128 => x as i128,
                -8 => i128::from(x as u8),
                -16 => i128::from(x as u16),
                -32 => i128::from(x as u32),
                -64 => i128::from(x as u64),
                -128 => (x as u128) as i128,
                _ => i128::from(x as i64),
            }
        }
        _ => {
            if src == dst {
                a
            } else if dst == 64 {
                bits(f64::from(f32::from_bits(a as u32)))
            } else {
                let narrow = float(a) as f32;
                if narrow.is_nan() { 0x7FC0_0000 } else { i128::from(narrow.to_bits()) }
            }
        }
    }
}

/// A whole number kept to the bits of a type `w` bits wide (64 where `w`
/// is 0), read back with a sign where the type has one.
fn wrap_to(r: i128, w: i128) -> i128 {
    let bits = if w == 0 { 64 } else { w.unsigned_abs() as u32 };
    if bits >= 128 {
        return r;
    }
    let shift = 128 - bits;
    if w >= 0 {
        (r << shift) >> shift
    } else {
        ((r as u128) << shift >> shift) as i128
    }
}

/// An operation on whole numbers of a type `w` bits wide (`Prim::Int`).
fn int_op(op: IntOp, w: i128, a: i128, b: i128) -> Option<i128> {
    let bits = if w == 0 { 64 } else { w.unsigned_abs() };
    if w == -128 {
        let (x, y) = (a as u128, b as u128);
        let r: Option<u128> = match op {
            IntOp::Add => x.checked_add(y),
            IntOp::Sub => x.checked_sub(y),
            IntOp::Mul => x.checked_mul(y),
            IntOp::Div => x.checked_div(y),
            IntOp::Rem => x.checked_rem(y),
            IntOp::Lt => Some(u128::from(x < y)),
            IntOp::Eq => Some(u128::from(x == y)),
            IntOp::And => Some(x & y),
            IntOp::Or => Some(x | y),
            IntOp::Xor => Some(x ^ y),
            IntOp::Shl => (y < 128).then(|| x << y).filter(|r| r >> y == x),
            IntOp::Shr => Some(if y >= 128 { 0 } else { x >> y }),
            IntOp::Below => (x < y).then_some(x),
            IntOp::WAdd => Some(x.wrapping_add(y)),
            IntOp::WMul => Some(x.wrapping_mul(y)),
        };
        return r.map(|r| r as i128);
    }
    let r = match op {
        IntOp::Add => a.checked_add(b)?,
        IntOp::Sub => a.checked_sub(b)?,
        IntOp::Mul => a.checked_mul(b)?,
        // Towards zero. The least integer divided by -1 does not fit; what is
        // left of that division is zero.
        IntOp::Div => {
            if b == 0 {
                return None;
            }
            a.checked_div(b)?
        }
        IntOp::Rem => match b {
            0 => return None,
            -1 => 0,
            _ => a.checked_rem(b)?,
        },
        IntOp::Lt => return Some(i128::from(a < b)),
        IntOp::Eq => return Some(i128::from(a == b)),
        // (Of two values of the type, each of these is one of it.)
        IntOp::And => return Some(a & b),
        IntOp::Or => return Some(a | b),
        IntOp::Xor => return Some(a ^ b),
        // Moved up and back down, an integer is itself only if nothing of
        // it was lost.
        IntOp::Shl => {
            if !(0..bits as i128).contains(&b) {
                return None;
            }
            let r = a.checked_shl(b as u32)?;
            if r >> b != a {
                return None;
            }
            r
        }
        IntOp::Shr => {
            if b < 0 {
                return None;
            }
            return Some(if b >= 127 { if a < 0 { -1 } else { 0 } } else { a >> b });
        }
        IntOp::Below => {
            if !(0 <= a && a < b) {
                return None;
            }
            a
        }
        IntOp::WAdd => return Some(wrap_to(a.wrapping_add(b), w)),
        IntOp::WMul => return Some(wrap_to(a.wrapping_mul(b), w)),
    };
    fit_to(r, w)
}

fn prim(p: Prim, args: &[Value]) -> Step<Value> {
    let [Value::Int(a), Value::Int(b)] = args else {
        return wrong();
    };
    let (a, b) = (*a, *b);
    let ua = a as u128;
    let result = match p {
        Prim::Int(op, w) => int_op(op, w, a, b),
        Prim::FAdd => float2(a, b, |x, y| x + y),
        Prim::FSub => float2(a, b, |x, y| x - y),
        Prim::FMul => float2(a, b, |x, y| x * y),
        Prim::FDiv => float2(a, b, |x, y| x / y),
        Prim::FLt => Some(i128::from(float(a) < float(b))),
        Prim::FEq => Some(i128::from(float(a) == float(b))),
        // The nearest number to an integer of any size: `as` rounds so.
        Prim::FOfInt => Some(bits(a as f64)),
        Prim::FToInt => {
            let whole = float(a).trunc();
            // Both bounds are powers of two, so they are exact.
            (whole >= -9223372036854775808.0 && whole < 9223372036854775808.0)
                .then_some(whole as i128)
        }
        Prim::FNarrow => {
            let narrow = float(a) as f32;
            Some(if narrow.is_nan() {
                0x7FC0_0000
            } else {
                i128::from(narrow.to_bits())
            })
        }
        Prim::FWiden => Some(bits(f64::from(f32::from_bits(ua as u32)))),
        Prim::FOfDecimal => Some(bits(of_decimal(a, b))),
        Prim::FDigits => decimal(a, b).map(|(digits, _)| digits),
        Prim::FExp10 => decimal(a, b).map(|(_, exp10)| exp10),
        Prim::FSqrt => Some(bits(float(a).sqrt())),
        Prim::FRound => match b {
            0 => Some(bits(float(a).floor())),
            1 => Some(bits(float(a).ceil())),
            2 => Some(bits(float(a).trunc())),
            3 => Some(bits(float(a).round_ties_even())),
            _ => None,
        },
        // Of two integers these have no meaning.
        Prim::FixedGet | Prim::FixedSet | Prim::Cast | Prim::Conv(..) | Prim::FloatAs(..) | Prim::FixedOf | Prim::FixedLen => None,
    };
    result.map(Value::Int).ok_or(Stop::Wrong)
}

/// Does an integer fit in a width: so many bits with a sign if the width is
/// positive, without one if it is negative?
fn fits(a: i128, width: i128) -> bool {
    if width > 0 {
        width >= 128 || (-(1i128 << (width - 1)) <= a && a < (1i128 << (width - 1)))
    } else if width < 0 {
        let width = width.unsigned_abs();
        a >= 0 && (width >= 127 || a < (1i128 << width))
    } else {
        false
    }
}

/// A floating point number is held as the integer with its bits: the low 64
/// of them.
fn float(bits: i128) -> f64 {
    f64::from_bits(bits as u64)
}

/// There is one NaN: quiet, with no sign and no payload. The bits are a
/// 64-bit integer with a sign.
fn bits(x: f64) -> i128 {
    if x.is_nan() {
        0x7FF8_0000_0000_0000
    } else {
        i128::from(x.to_bits() as i64)
    }
}

fn float2(a: i128, b: i128, op: impl Fn(f64, f64) -> f64) -> Option<i128> {
    Some(bits(op(float(a), float(b))))
}

/// `digits * 10^exp10`, to the nearest number.
fn of_decimal(digits: i128, exp10: i128) -> f64 {
    if digits == 0 {
        0.0
    } else if exp10 > 400 {
        if digits < 0 {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        }
    } else if exp10 < -400 {
        if digits < 0 {
            -0.0
        } else {
            0.0
        }
    } else {
        format!("{digits}e{exp10}").parse().unwrap_or(f64::NAN)
    }
}

/// A number to `p` digits, 1 to 17: the digits as an integer, without the
/// sign, and the power of ten they are to be multiplied by. Zero is `(0, 0)`.
fn decimal(a: i128, p: i128) -> Option<(i128, i128)> {
    let x = float(a).abs();
    if !(1..=17).contains(&p) || !x.is_finite() {
        return None;
    }
    if x == 0.0 {
        return Some((0, 0));
    }
    let p = p as usize;
    let text = format!("{:.*e}", p - 1, x);
    let (mantissa, exponent) = text.split_once('e')?;
    let digits: i128 = mantissa.replace('.', "").parse().ok()?;
    let exponent: i128 = exponent.parse().ok()?;
    Some((digits, exponent - (p as i128 - 1)))
}

/// The name a constructor is shown under.
fn ctor_name(names: &[String], tag: u64) -> Option<&str> {
    usize::try_from(tag)
        .ok()
        .and_then(|i| names.get(i))
        .map(String::as_str)
}

/// The characters of a text, if the value is one: the prelude's `Str`, whose
/// constructors are shown under names no program can write.
fn text_of(names: &[String], v: &Value) -> Option<String> {
    let mut out = String::new();
    let mut at = v;
    loop {
        let Value::Data(d) = at else { return None };
        match (ctor_name(names, d.tag as u64)?, d.fields.as_slice()) {
            ("%end", []) => return Some(out),
            ("%char", [Value::Int(code), rest]) => {
                // A code that is no character is U+FFFD.
                out.push(
                    u32::try_from(*code)
                        .ok()
                        .and_then(char::from_u32)
                        .unwrap_or('\u{FFFD}'),
                );
                at = rest;
            }
            _ => return None,
        }
    }
}

/// A text inside another value: in quotes.
fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A value as it is shown. A text is shown as its characters; inside another
/// value, in quotes.
fn show(names: &[String], v: &Value) -> String {
    match text_of(names, v) {
        Some(text) => text,
        None => show_inner(names, v),
    }
}

fn show_inner(names: &[String], v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        Value::Data(d) => {
            if let Some(text) = text_of(names, v) {
                return quoted(&text);
            }
            let args: Vec<String> = d.fields.iter().map(|f| show_inner(names, f)).collect();
            let args = args.join(", ");
            if d.tag == 0 {
                return format!("({args})");
            }
            // The constructors that build arrays are above every declared one.
            if d.tag >= 4611686018427387904 {
                return format!("[{args}]");
            }
            let name = usize::try_from(d.tag)
                .ok()
                .and_then(|i| names.get(i).cloned())
                .unwrap_or_else(|| format!("#{}", d.tag));
            if d.fields.is_empty() {
                name
            } else {
                format!("{name}({args})")
            }
        }
        Value::Clo(c) => format!("<fn {}>", c.func),
        Value::Cont(id) => format!("<resumption {id}>"),
        Value::Label(id) => format!("<label {id}>"),
        Value::Ref(addr, _) => format!("<ref {addr}>"),
    }
}

impl Vm {
    /// Run to the end.
    fn run(&mut self) -> Stop {
        loop {
            if let Err(stop) = self.step() {
                return stop;
            }
        }
    }
}

fn machine(program: Program, input: VecDeque<String>) -> Vm {
    let functions = program.codes.len();
    Vm {
        codes: Rc::new(program.codes),
        functions,
        code: program.main,
        pc: 0,
        locals: Vec::new(),
        frames: Vec::new(),
        conts: Vec::new(),
        labels: 0,
        cells: Vec::new(),
        input,
        out: BufWriter::new(io::stdout()),
        shared_names: Rc::new(program.fn_names),
        line: String::new(),
        names: Rc::new(program.names),
        pool: Vec::new(),
        drops: Rc::new(program.drops),
        static_at: Rc::new(program.static_at),
        heap: Rc::new(Heap::new()),
    }
}

/// What every machine of a program has of the first's: the code, the names
/// and the cells, shared. Taken by the machine that makes a callback
/// (`callback`), for the machines of the threads C starts that call it: they
/// read nothing of a machine that may be running.
struct Kin {
    codes: Rc<Vec<Vec<Instr>>>,
    functions: usize,
    names: Rc<Vec<String>>,
    drops: Rc<HashMap<usize, usize>>,
    static_at: Rc<Vec<usize>>,
    heap: Rc<Heap>,
    shared_names: Rc<Vec<String>>,
}

// (What crosses from one thread to another is held to it by the compiler:
// values through cells and callbacks, and what the machines share.)
const _: () = {
    const fn crosses<T: Send + Sync>() {}
    crosses::<Value>();
    crosses::<Kin>();
};

fn kin(vm: &Vm) -> Kin {
    Kin {
        codes: Rc::clone(&vm.codes),
        functions: vm.functions,
        names: Rc::clone(&vm.names),
        drops: Rc::clone(&vm.drops),
        static_at: Rc::clone(&vm.static_at),
        heap: Rc::clone(&vm.heap),
        shared_names: Rc::clone(&vm.shared_names),
    }
}

/// Another machine of the same program, for a thread of the system's: the
/// same code and shared cells, nothing else of the first's.
fn sibling(kin: &Kin) -> Vm {
    Vm {
        codes: Rc::clone(&kin.codes),
        functions: kin.functions,
        // (Set by the call it is made for.)
        code: 0,
        pc: 0,
        locals: Vec::new(),
        frames: Vec::new(),
        conts: Vec::new(),
        labels: 0,
        cells: Vec::new(),
        input: VecDeque::new(),
        out: BufWriter::new(io::stdout()),
        names: Rc::clone(&kin.names),
        pool: Vec::new(),
        drops: Rc::clone(&kin.drops),
        static_at: Rc::clone(&kin.static_at),
        heap: Rc::clone(&kin.heap),
        shared_names: Rc::clone(&kin.shared_names),
        line: String::new(),
    }
}

/// Run to the end and say how it ended, as the process's exit code.
fn finish(vm: &mut Vm) -> u8 {
    // A `main` that gives nothing shows nothing, as natively. Run for
    // `glorious run` (`GLORIOUS_RUN`): what went wrong is said by the
    // compiler, which finds where.
    let for_run = std::env::var_os("GLORIOUS_RUN").is_some();
    match vm.run() {
        Stop::Halt(v) => {
            let line = show(&vm.names, &v);
            if line != "()" {
                writeln!(vm.out, "{line}").expect("cannot write to standard output");
            }
            vm.out.flush().expect("cannot write to standard output");
            0
        }
        Stop::Wrong | Stop::Back(_) => {
            vm.out.flush().expect("cannot write to standard output");
            if !for_run {
                eprintln!("the program went wrong");
            }
            2
        }
    }
}

/// What follows the program on its command line: read as numbers one at a
/// time, where it asks for one (host operation 1), so that a program that
/// does not may be given anything (its arguments, `std::host::args`).
fn inputs(rest: &[String]) -> Result<VecDeque<String>, String> {
    Ok(rest.iter().cloned().collect())
}

/// The next number of the input, or none at its end; one that is not a
/// number stops the program, as a command line it cannot read does.
pub(crate) fn next_number(input: &mut VecDeque<String>) -> Option<i64> {
    let a = input.pop_front()?;
    match a.parse::<i64>() {
        Ok(n) => Some(n),
        Err(_) => {
            eprintln!("input `{a}` is not a 64-bit integer");
            std::process::exit(64)
        }
    }
}

/// What marks a program put at the end of this executable, before its length.
const BUNDLE: &[u8; 8] = b"GLBUNDLE";

/// The program at the end of this executable, if one was put there, and how
/// long the executable is without it.
fn bundled() -> Option<(Vec<u8>, u64)> {
    use std::io::{Read, Seek, SeekFrom};
    let mut file = std::fs::File::open(std::env::current_exe().ok()?).ok()?;
    let size = file.metadata().ok()?.len();
    if size < 16 {
        return None;
    }
    let mut tail = [0u8; 16];
    file.seek(SeekFrom::Start(size - 16)).ok()?;
    file.read_exact(&mut tail).ok()?;
    if &tail[..8] != BUNDLE {
        return None;
    }
    let length = u64::from_le_bytes(tail[8..].try_into().ok()?);
    let start = size.checked_sub(16 + length)?;
    let mut bytes = vec![0u8; length as usize];
    file.seek(SeekFrom::Start(start)).ok()?;
    file.read_exact(&mut bytes).ok()?;
    Some((bytes, start))
}

/// What a program built ahead of time starts with, at the end of this
/// executable: then the program loaded (`image.rs`), and its machine code.
const AHEAD: &[u8; 8] = b"GLAHEAD1";

/// A program built ahead of time: loaded and rewritten, written out.
fn ahead(program: &Program) -> Vec<u8> {
    let mut out = AHEAD.to_vec();
    out.extend_from_slice(&image::write(program));
    out
}

/// A program built ahead of time, read back.
fn read_ahead(bytes: &[u8]) -> Decoded<Program> {
    image::read(&bytes[AHEAD.len()..])
}

/// Decode a Glorious bytecode file (`GLBC`), loaded image (`GLLOAD`), or ahead-of-time image (`GLAHEAD1`).
pub(crate) fn decode_any(bytes: &[u8]) -> Decoded<Program> {
    if bytes.starts_with(AHEAD) {
        read_ahead(bytes)
    } else if bytes.starts_with(image::MAGIC) {
        image::read(bytes)
    } else {
        decode(bytes)
    }
}

/// Write an executable that is this one with a program at its end: run, it
/// runs the program.
fn bundle(program: &[u8], out: &str) -> std::io::Result<()> {
    let mut exe = std::fs::read(std::env::current_exe()?)?;
    if let Some((_, own)) = bundled() {
        exe.truncate(own as usize);
    }
    exe.extend_from_slice(program);
    exe.extend_from_slice(BUNDLE);
    exe.extend_from_slice(&(program.len() as u64).to_le_bytes());
    std::fs::write(out, exe)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(out, std::fs::Permissions::from_mode(0o755))?;
    }
    Ok(())
}

pub fn cli_main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // An executable with a program at its end is that program: what it is
    // given is the program's input.
    if let Some((bytes, _)) = bundled() {
        let input = match inputs(&args) {
            Ok(input) => input,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(64);
            }
        };
        // (Built ahead of time: loaded already.)
        if bytes.starts_with(AHEAD) {
            let program = match read_ahead(&bytes) {
                Ok(read) => read,
                Err(e) => {
                    eprintln!("the program at the end of this executable cannot be read: {e}");
                    return ExitCode::from(1);
                }
            };
            let mut vm = machine(program, input);
            return ExitCode::from(finish(&mut vm));
        }
        let program = match decode(&bytes) {
            Ok(program) => program,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(1);
            }
        };
        let mut vm = machine(program, input);
        return ExitCode::from(finish(&mut vm));
    }
    let mut bundling = false;
    let mut dump = false;
    let mut miri_mode = false;
    let mut miri_check_leaks = false;
    let mut miri_tree_borrows = true;
    while let Some(first) = args.first() {
        match first.as_str() {
            // (The interpreter is the one engine here: native code is built by
            // `glorious native`.)
            "--backend=interp" => {}
            "--bundle" => bundling = true,
            "--dump" => dump = true,
            "--miri" => miri_mode = true,
            "--miri-check-leaks" => {
                miri_mode = true;
                miri_check_leaks = true;
            }
            "--miri-tree-borrows" => {
                miri_mode = true;
                miri_tree_borrows = true;
            }
            "--miri-no-tree-borrows" => {
                miri_mode = true;
                miri_tree_borrows = false;
            }
            _ => break,
        }
        args.remove(0);
    }
    let Some((path, rest)) = args.split_first() else {
        eprintln!(
            "usage: glorious-vm [--dump] [--miri] [--miri-check-leaks] [--miri-tree-borrows|--miri-no-tree-borrows] FILE [INPUT...]\n       glorious-vm --bundle FILE OUT"
        );
        return ExitCode::from(64);
    };
    // (What follows the file is the program's input, or where to write.)
    let input = match inputs(if bundling { &[] } else { rest }) {
        Ok(input) => input,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(64);
        }
    };
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(1);
        }
    };
    if bundling {
        // `--bundle FILE OUT`: an executable of the program's own, written
        // here with no other tool.
        let Some(out) = rest.first() else {
            eprintln!("usage: glorious-vm --bundle FILE OUT");
            return ExitCode::from(64);
        };
        // Loaded here, once, not each time it starts.
        let program = match decode(&bytes) {
            Ok(program) => program,
            Err(e) => {
                eprintln!("{path}: {e}");
                return ExitCode::from(1);
            }
        };
        return match bundle(&ahead(&program), out) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{out}: {e}");
                ExitCode::from(1)
            }
        };
    }
    let program = match decode_any(&bytes) {
        Ok(program) => program,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(1);
        }
    };
    if dump {
        // The instructions as they were read, for whoever works on a backend.
        for (f, code) in program.codes.iter().enumerate() {
            println!("function {f} starts {:?}", program.starts[f]);
            for (pc, instr) in code.iter().enumerate() {
                println!("  {pc}: {instr:?}");
            }
        }
        return ExitCode::SUCCESS;
    }
    if miri_mode {
        let config = miri::MiriConfig {
            check_leaks: miri_check_leaks,
            tree_borrows: miri_tree_borrows,
            ..miri::MiriConfig::default()
        };
        return match miri::run_program_miri(program, input, config) {
            Ok(res) => {
                let mut out = BufWriter::new(io::stdout());
                if !res.output.is_empty() {
                    let _ = out.write_all(res.output.as_bytes());
                }
                if res.value != "()" {
                    let _ = writeln!(out, "{}", res.value);
                }
                let _ = out.flush();
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{err}");
                ExitCode::from(2)
            }
        };
    }
    let mut vm = machine(program, input);
    ExitCode::from(finish(&mut vm))
}

mod image;
pub mod miri;
mod par;
mod rt3;

pub use miri::{
    AccessKind, AllocId, AllocKind, AllocRecord, BorrowKind, BorrowNode, BorrowTree, BytePermMap,
    InitMask, LeakedAlloc, Location, MiriChecker, MiriConfig, MiriError, MiriPointer,
    MiriRunResult, MiriStats, MiriValue, Permission, Provenance, TagId, run_miri,
    run_miri_with_config,
};
