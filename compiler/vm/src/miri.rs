//! Strict Undefined-Behavior checker mode (`--miri`) for the Glorious VM.
//!
//! Executes Glorious bytecode on an abstract machine with tracked virtual memory:
//! - Monotonic, never-reused [`AllocId`]s with size, alignment, liveness, and
//!   per-byte/per-slot [`InitMask`] bitmaps.
//! - Pointer [`Provenance`] with per-pointer Tree Borrows [`TagId`]s and
//!   per-allocation [`BorrowTree`] state machines (matching Rust Miri's Tree Borrows).
//! - Immediate structured [`MiriError`] diagnostics for Use-After-Free,
//!   Double-Free, Out-of-Bounds, Invalid Provenance, Unaligned Access,
//!   Uninitialized Read, Tree Borrows Aliasing / Shared-Write Violations,
//!   and optional Memory Leak detection at program exit.

use super::*;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::fmt;
use std::io::Write;

// ---------------------------------------------------------------- core types

/// Monotonically increasing allocation identifier. Never reused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct AllocId(pub u64);

impl fmt::Display for AllocId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AllocId({})", self.0)
    }
}

/// Kind of allocation tracked by Miri.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocKind {
    /// Heap allocation (`MemOp::Alloc`, `AllocUnset`, `Realloc`, `ReallocUnset`).
    Heap,
    /// Scoped stack cell (`Instr::Cell`).
    Cell,
    /// Static program data block (`MemOp::StaticAt`).
    Static,
}

impl fmt::Display for AllocKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AllocKind::Heap => write!(f, "Heap"),
            AllocKind::Cell => write!(f, "Cell"),
            AllocKind::Static => write!(f, "Static"),
        }
    }
}

/// Bytecode location identifying a function and program counter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub func_index: usize,
    pub func_name: String,
    pub pc: usize,
}

impl Location {
    pub fn new(func_index: usize, func_name: impl Into<String>, pc: usize) -> Self {
        Self { func_index, func_name: func_name.into(), pc }
    }

    pub fn synthetic(label: impl Into<String>) -> Self {
        Self { func_index: 0, func_name: label.into(), pc: 0 }
    }
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fn {} (func #{}) @ pc {}", self.func_name, self.func_index, self.pc)
    }
}

/// Borrow tag identifier for Tree Borrows aliasing provenance tracking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TagId {
    /// Root tag created with an allocation (starts `Active` over all bytes).
    Root(AllocId),
    /// Derived tag created by retagging (`&T`, `&mut T`, `&UnsafeCell<T>`, or raw pointer).
    Derived(u64),
}

impl fmt::Display for TagId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TagId::Root(id) => write!(f, "Root({id})"),
            TagId::Derived(n) => write!(f, "Tag({n})"),
        }
    }
}

/// Kind of borrow that created a tag in an allocation's [`BorrowTree`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BorrowKind {
    /// Allocation root owner (`Active`).
    Root,
    /// Shared reference `&T` outside `UnsafeCell` (`Frozen`).
    Shared,
    /// Mutable/unique reference `&mut T` (`Reserved`, transitions to `Active` on first child write).
    Mut,
    /// Interior-mutable reference `&UnsafeCell<T>` (`Reserved` with `is_interior_mut = true`).
    InteriorMut,
    /// Raw pointer `*mut T` / `*const T` (`Reserved` with `is_interior_mut = true`).
    Raw,
}

impl fmt::Display for BorrowKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BorrowKind::Root => write!(f, "Root"),
            BorrowKind::Shared => write!(f, "&T"),
            BorrowKind::Mut => write!(f, "&mut T"),
            BorrowKind::InteriorMut => write!(f, "&UnsafeCell<T>"),
            BorrowKind::Raw => write!(f, "*mut/*const"),
        }
    }
}

/// Per-byte Tree Borrows permission state for a tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Permission {
    /// Initial state for `&mut T`, `&UnsafeCell<T>`, and raw pointers.
    /// `conflicted` is set when a protected non-interior-mut `Reserved` tag observes a foreign read.
    Reserved { conflicted: bool },
    /// Mutable tag that has performed a child write.
    Active,
    /// Read-only permission (initial state for `&T`, or demoted from `Active` after a foreign read).
    Frozen,
    /// Invalidated tag: any future read or write through this tag (or its descendants) is UB.
    Disabled,
}

impl fmt::Display for Permission {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Permission::Reserved { conflicted: false } => write!(f, "Reserved"),
            Permission::Reserved { conflicted: true } => write!(f, "Reserved(conflicted)"),
            Permission::Active => write!(f, "Active"),
            Permission::Frozen => write!(f, "Frozen"),
            Permission::Disabled => write!(f, "Disabled"),
        }
    }
}

/// Pointer provenance tagging an address with its allocation, Tree Borrows tag,
/// and interior-mutability (`UnsafeCell` / raw) flag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Provenance {
    pub alloc_id: AllocId,
    pub tag: TagId,
    pub is_interior_mut: bool,
}

impl Provenance {
    /// Root provenance for a freshly allocated block.
    pub fn root(alloc_id: AllocId) -> Self {
        Self { alloc_id, tag: TagId::Root(alloc_id), is_interior_mut: false }
    }

    /// Derived provenance carrying a child borrow tag.
    pub fn derived(alloc_id: AllocId, tag: TagId, is_interior_mut: bool) -> Self {
        Self { alloc_id, tag, is_interior_mut }
    }
}

/// A virtual address paired with optional pointer provenance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MiriPointer {
    pub addr: u64,
    pub prov: Option<Provenance>,
}

impl MiriPointer {
    pub fn new(addr: u64, alloc_id: AllocId) -> Self {
        Self { addr, prov: Some(Provenance::root(alloc_id)) }
    }

    pub fn with_prov(addr: u64, prov: Provenance) -> Self {
        Self { addr, prov: Some(prov) }
    }

    pub fn dangling(addr: u64) -> Self {
        Self { addr, prov: None }
    }
}

/// Kind of memory operation that triggered a Miri diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessKind {
    Read,
    Write,
    Deref,
    Free,
    Realloc,
    CopySrc,
    CopyDst,
    Compare,
    Offset,
    Atomic,
    Borrow,
    Index,
}

impl fmt::Display for AccessKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AccessKind::Read => write!(f, "Read"),
            AccessKind::Write => write!(f, "Write"),
            AccessKind::Deref => write!(f, "Deref"),
            AccessKind::Free => write!(f, "Free"),
            AccessKind::Realloc => write!(f, "Realloc"),
            AccessKind::CopySrc => write!(f, "CopySrc"),
            AccessKind::CopyDst => write!(f, "CopyDst"),
            AccessKind::Compare => write!(f, "Compare"),
            AccessKind::Offset => write!(f, "Offset"),
            AccessKind::Atomic => write!(f, "Atomic"),
            AccessKind::Borrow => write!(f, "Borrow"),
            AccessKind::Index => write!(f, "Index"),
        }
    }
}

// ---------------------------------------------------------------- init bitmap

/// Compact per-byte (or per-slot) initialization bitmap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitMask {
    len: usize,
    bits: Vec<u64>,
}

impl InitMask {
    /// Create a bitmap for `len` bytes/slots, all initialized (`true`) or uninitialized (`false`).
    pub fn new(len: usize, initialized: bool) -> Self {
        let words = len.div_ceil(64);
        let mut bits = if initialized { vec![u64::MAX; words] } else { vec![0u64; words] };
        if initialized && len % 64 != 0 {
            if let Some(last) = bits.last_mut() {
                *last = (1u64 << (len % 64)) - 1;
            }
        }
        Self { len, bits }
    }

    /// Number of bytes/slots tracked by this bitmap.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns whether byte/slot `idx` is initialized.
    pub fn is_init(&self, idx: usize) -> bool {
        if idx >= self.len {
            return false;
        }
        (self.bits[idx / 64] & (1u64 << (idx % 64))) != 0
    }

    /// Set initialization state of byte/slot `idx`.
    pub fn set_init(&mut self, idx: usize, val: bool) {
        if idx >= self.len {
            return;
        }
        let mask = 1u64 << (idx % 64);
        if val {
            self.bits[idx / 64] |= mask;
        } else {
            self.bits[idx / 64] &= !mask;
        }
    }

    /// Set initialization state for `[start, start + count)`.
    pub fn set_range(&mut self, start: usize, count: usize, val: bool) {
        let end = start.saturating_add(count).min(self.len);
        for i in start..end {
            self.set_init(i, val);
        }
    }

    /// Returns the first uninitialized offset within `[start, start + count)`, if any.
    pub fn first_uninit(&self, start: usize, count: usize) -> Option<usize> {
        let end = start.saturating_add(count);
        for i in start..end {
            if !self.is_init(i) {
                return Some(i);
            }
        }
        None
    }

    /// Returns `true` iff every byte/slot in `[start, start + count)` is initialized.
    pub fn is_range_init(&self, start: usize, count: usize) -> bool {
        self.first_uninit(start, count).is_none()
    }

    /// Snapshot `count` bits starting at `start` into a `Vec<bool>`.
    pub fn snapshot(&self, start: usize, count: usize) -> Vec<bool> {
        (start..start.saturating_add(count)).map(|i| self.is_init(i)).collect()
    }

    /// Apply a `Vec<bool>` snapshot at `dst`.
    pub fn apply_snapshot(&mut self, dst: usize, snap: &[bool]) {
        for (i, &b) in snap.iter().enumerate() {
            self.set_init(dst + i, b);
        }
    }
}

// ---------------------------------------------------------------- errors

/// Details of a single leaked heap allocation reported at program exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeakedAlloc {
    pub alloc_id: AllocId,
    pub size: usize,
    pub align: usize,
    pub base: u64,
    pub alloc_loc: Location,
}

/// Structured Undefined Behavior diagnostic produced by `--miri`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MiriError {
    UseAfterFree {
        alloc_id: AllocId,
        alloc_kind: AllocKind,
        access: AccessKind,
        addr: u64,
        alloc_loc: Location,
        free_loc: Location,
        loc: Location,
    },
    DoubleFree {
        alloc_id: AllocId,
        addr: u64,
        alloc_loc: Location,
        first_free_loc: Location,
        loc: Location,
    },
    OutOfBounds {
        alloc_id: Option<AllocId>,
        access: AccessKind,
        addr: i128,
        access_size: usize,
        alloc_base: u64,
        alloc_size: usize,
        loc: Location,
    },
    InvalidProvenance {
        access: AccessKind,
        addr: i128,
        expected_alloc: Option<AllocId>,
        target_alloc: Option<AllocId>,
        reason: String,
        loc: Location,
    },
    UnalignedAccess {
        alloc_id: AllocId,
        access: AccessKind,
        addr: u64,
        required_align: usize,
        loc: Location,
    },
    UninitializedRead {
        alloc_id: AllocId,
        access: AccessKind,
        offset: usize,
        access_size: usize,
        first_uninit_offset: usize,
        loc: Location,
    },
    AliasingViolation {
        alloc_id: AllocId,
        tag: TagId,
        conflicting_tag: Option<TagId>,
        access: AccessKind,
        offset: usize,
        access_size: usize,
        permission: Permission,
        protected: bool,
        reason: String,
        loc: Location,
    },
    WriteThroughSharedRef {
        alloc_id: AllocId,
        tag: TagId,
        shared_tag: TagId,
        access: AccessKind,
        offset: usize,
        access_size: usize,
        reason: String,
        loc: Location,
    },
    MemoryLeak {
        leaks: Vec<LeakedAlloc>,
        total_bytes: usize,
    },
    InvalidLayout {
        size: i128,
        align: i128,
        reason: String,
        loc: Location,
    },
    RuntimeFault {
        message: String,
        loc: Location,
    },
}

impl fmt::Display for MiriError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MiriError::UseAfterFree { alloc_id, alloc_kind, access, addr, alloc_loc, free_loc, loc } => {
                writeln!(
                    f,
                    "error[miri::use-after-free]: use-after-free on {alloc_id} ({alloc_kind}) during {access} at 0x{addr:016x}"
                )?;
                writeln!(f, "  --> at {loc}")?;
                writeln!(f, "  note: {alloc_id} was allocated at {alloc_loc}")?;
                write!(f, "  note: {alloc_id} was freed at {free_loc}")
            }
            MiriError::DoubleFree { alloc_id, addr, alloc_loc, first_free_loc, loc } => {
                writeln!(f, "error[miri::double-free]: double-free on {alloc_id} at 0x{addr:016x}")?;
                writeln!(f, "  --> at {loc}")?;
                writeln!(f, "  note: {alloc_id} was allocated at {alloc_loc}")?;
                write!(f, "  note: {alloc_id} was first freed at {first_free_loc}")
            }
            MiriError::OutOfBounds { alloc_id, access, addr, access_size, alloc_base, alloc_size, loc } => {
                let offset = *addr - i128::from(*alloc_base);
                match alloc_id {
                    Some(id) => writeln!(
                        f,
                        "error[miri::out-of-bounds]: out-of-bounds {access} of {access_size} byte(s) at offset {offset:+} in {id} of size {alloc_size} (valid range [0, {alloc_size}))"
                    )?,
                    None => writeln!(
                        f,
                        "error[miri::out-of-bounds]: out-of-bounds {access} at index {addr} (valid range [0, {alloc_size}))"
                    )?,
                }
                write!(f, "  --> at {loc}")
            }
            MiriError::InvalidProvenance { access, addr, expected_alloc, target_alloc, reason, loc } => {
                writeln!(
                    f,
                    "error[miri::invalid-provenance]: invalid provenance during {access} at 0x{:016x}: {reason}",
                    *addr as u64
                )?;
                if let Some(exp) = expected_alloc {
                    writeln!(f, "  note: pointer provenance is {exp}")?;
                }
                if let Some(tgt) = target_alloc {
                    writeln!(f, "  note: target address belongs to {tgt}")?;
                }
                write!(f, "  --> at {loc}")
            }
            MiriError::UnalignedAccess { alloc_id, access, addr, required_align, loc } => {
                let rem = *addr % (*required_align as u64);
                writeln!(
                    f,
                    "error[miri::unaligned-access]: unaligned {access} at 0x{addr:016x} in {alloc_id}: address is not aligned to {required_align} byte(s) (addr % {required_align} == {rem})"
                )?;
                write!(f, "  --> at {loc}")
            }
            MiriError::UninitializedRead { alloc_id, access, offset, access_size, first_uninit_offset, loc } => {
                writeln!(
                    f,
                    "error[miri::uninitialized-read]: reading uninitialized memory in {alloc_id} during {access} at offset {offset} (size {access_size} byte(s); first uninitialized offset {first_uninit_offset})"
                )?;
                write!(f, "  --> at {loc}")
            }
            MiriError::AliasingViolation {
                alloc_id,
                tag,
                conflicting_tag,
                access,
                offset,
                access_size,
                permission,
                protected,
                reason,
                loc,
            } => {
                let prot = if *protected { " [protected]" } else { "" };
                writeln!(
                    f,
                    "error[miri::aliasing-violation]: Tree Borrows aliasing violation on {alloc_id} during {access} via {tag} at offset {offset} (size {access_size} byte(s), state {permission}{prot}): {reason}"
                )?;
                if let Some(conflict) = conflicting_tag {
                    writeln!(f, "  note: conflicting/invalidating tag: {conflict}")?;
                }
                write!(f, "  --> at {loc}")
            }
            MiriError::WriteThroughSharedRef {
                alloc_id,
                tag,
                shared_tag,
                access,
                offset,
                access_size,
                reason,
                loc,
            } => {
                writeln!(
                    f,
                    "error[miri::write-through-shared-ref]: Tree Borrows write through shared (Frozen) reference on {alloc_id} during {access} via {tag} (derived from {shared_tag}) at offset {offset} (size {access_size} byte(s)): {reason}"
                )?;
                write!(f, "  --> at {loc}")
            }
            MiriError::MemoryLeak { leaks, total_bytes } => {
                writeln!(
                    f,
                    "error[miri::memory-leak]: memory leak detected at program exit: {} live heap allocation(s) totaling {total_bytes} byte(s)",
                    leaks.len()
                )?;
                for (idx, leak) in leaks.iter().enumerate() {
                    if idx > 0 {
                        writeln!(f)?;
                    }
                    write!(
                        f,
                        "  - {}: {} byte(s) (align {}) at 0x{:016x}, allocated at {}",
                        leak.alloc_id, leak.size, leak.align, leak.base, leak.alloc_loc
                    )?;
                }
                Ok(())
            }
            MiriError::InvalidLayout { size, align, reason, loc } => {
                writeln!(f, "error[miri::invalid-layout]: invalid layout (size={size}, align={align}): {reason}")?;
                write!(f, "  --> at {loc}")
            }
            MiriError::RuntimeFault { message, loc } => {
                writeln!(f, "error[miri::runtime-fault]: {message}")?;
                write!(f, "  --> at {loc}")
            }
        }
    }
}

impl std::error::Error for MiriError {}

// ---------------------------------------------------------------- configuration & stats

/// Configuration for Miri UB checking.
#[derive(Debug, Clone)]
pub struct MiriConfig {
    /// When `true`, report any live heap allocations still unfreed at program exit.
    pub check_leaks: bool,
    /// When `true`, `MemOp::Offset` / `ptr_offset` strictly requires the resulting address
    /// to remain within `[0, size)` (for non-empty allocations).
    pub strict_pointer_offset: bool,
    /// When `true` (default), enforce Tree Borrows aliasing & provenance tag verification.
    pub tree_borrows: bool,
}

impl Default for MiriConfig {
    fn default() -> Self {
        Self { check_leaks: false, strict_pointer_offset: true, tree_borrows: true }
    }
}

/// Execution and allocation statistics collected by Miri.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MiriStats {
    pub steps: u64,
    pub total_allocs: u64,
    pub total_frees: u64,
    pub total_retags: u64,
    pub live_heap_allocs: usize,
    pub live_heap_bytes: usize,
}

/// Result of a clean Miri execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MiriRunResult {
    /// Formatted final value produced by `main`.
    pub value: String,
    /// Captured stdout output (when run via library API).
    pub output: String,
    /// Execution and allocation statistics.
    pub stats: MiriStats,
}

// ---------------------------------------------------------------- Miri values

/// A runtime value in the Miri abstract machine, preserving pointer provenance.
#[derive(Clone, Debug)]
pub enum MiriValue {
    Int { val: i128, prov: Option<Provenance> },
    Data(Rc<MiriData>),
    Clo(Rc<MiriClo>),
    Cont(usize),
    Label(u64),
    Ref { addr: u64, prov: Option<Provenance>, path: Path, ref_size: Option<usize> },
}

#[derive(Clone, Debug)]
pub struct MiriData {
    pub tag: u64,
    pub fields: Vec<MiriValue>,
}

#[derive(Clone, Debug)]
pub struct MiriClo {
    pub func: usize,
    pub caps: Vec<MiriValue>,
}

impl MiriValue {
    pub fn int(val: i128) -> Self {
        MiriValue::Int { val, prov: None }
    }

    pub fn ptr(p: MiriPointer) -> Self {
        MiriValue::Int { val: i128::from(p.addr), prov: p.prov }
    }

    pub fn unit() -> Self {
        MiriValue::Data(Rc::new(MiriData { tag: 0, fields: Vec::new() }))
    }

    pub fn data(tag: u64, fields: Vec<MiriValue>) -> Self {
        MiriValue::Data(Rc::new(MiriData { tag, fields }))
    }

    fn as_ptr_int(&self) -> Option<(i128, Option<Provenance>)> {
        match self {
            MiriValue::Int { val, prov } => Some((*val, *prov)),
            MiriValue::Ref { addr, prov, path, .. } if steps(path).is_empty() => {
                Some((i128::from(*addr), *prov))
            }
            MiriValue::Data(d) => match d.fields.as_slice() {
                [MiriValue::Int { val, prov }] => Some((*val, *prov)),
                _ => None,
            },
            _ => None,
        }
    }
}

fn miri_part<'a>(mut v: &'a MiriValue, path: &[PathStep], loc: &Location) -> Result<&'a MiriValue, MiriError> {
    for &(built, i) in path {
        match v {
            MiriValue::Data(d) if built == 0 || d.tag == built - 1 => {
                let len = d.fields.len();
                v = d.fields.get(i).ok_or_else(|| MiriError::OutOfBounds {
                    alloc_id: None,
                    access: AccessKind::Index,
                    addr: i as i128,
                    access_size: 1,
                    alloc_base: 0,
                    alloc_size: len,
                    loc: loc.clone(),
                })?;
            }
            _ => {
                return Err(MiriError::RuntimeFault {
                    message: "field path does not match value constructor".into(),
                    loc: loc.clone(),
                });
            }
        }
    }
    Ok(v)
}

fn miri_part_mut<'a>(mut v: &'a mut MiriValue, path: &[PathStep], loc: &Location) -> Result<&'a mut MiriValue, MiriError> {
    for &(built, i) in path {
        match v {
            MiriValue::Data(d) if built == 0 || d.tag == built - 1 => {
                let len = d.fields.len();
                v = Rc::make_mut(d).fields.get_mut(i).ok_or_else(|| MiriError::OutOfBounds {
                    alloc_id: None,
                    access: AccessKind::Index,
                    addr: i as i128,
                    access_size: 1,
                    alloc_base: 0,
                    alloc_size: len,
                    loc: loc.clone(),
                })?;
            }
            _ => {
                return Err(MiriError::RuntimeFault {
                    message: "field path does not match value constructor".into(),
                    loc: loc.clone(),
                });
            }
        }
    }
    Ok(v)
}

fn miri_tag_at(mut at: &MiriValue, path: &[MiriValue]) -> MiriValue {
    for step in path {
        let next = match (at, step) {
            (MiriValue::Data(d), MiriValue::Int { val: i, .. }) => {
                usize::try_from(*i).ok().and_then(|i| d.fields.get(i))
            }
            _ => None,
        };
        match next {
            Some(v) => at = v,
            None => return MiriValue::int(-1),
        }
    }
    match at {
        MiriValue::Data(d) => MiriValue::int(i128::from(d.tag)),
        _ => MiriValue::int(-1),
    }
}

// ---------------------------------------------------------------- Tree Borrows

/// Compact per-byte [`Permission`] map over `[0, size)` stored as coalesced change-points.
///
/// Creation is O(1) regardless of allocation size; lookups are O(log K) where K is the number
/// of distinct contiguous permission runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BytePermMap {
    size: usize,
    points: BTreeMap<usize, Permission>,
}

impl BytePermMap {
    /// Create a permission map for `size` bytes initialized uniformly to `initial`.
    pub fn new(size: usize, initial: Permission) -> Self {
        let mut points = BTreeMap::new();
        if size > 0 {
            points.insert(0, initial);
        }
        Self { size, points }
    }

    pub fn size(&self) -> usize {
        self.size
    }

    /// Return the permission at byte offset `offset`.
    pub fn get(&self, offset: usize) -> Permission {
        if offset >= self.size {
            return Permission::Disabled;
        }
        self.points
            .range(..=offset)
            .next_back()
            .map(|(_, &p)| p)
            .unwrap_or(Permission::Disabled)
    }

    /// Enumerate maximal constant-permission sub-ranges `(start, end, perm)` intersecting `[start, start + len)`.
    pub fn ranges_in(&self, start: usize, len: usize) -> Vec<(usize, usize, Permission)> {
        if len == 0 || start >= self.size {
            return Vec::new();
        }
        let end = start.saturating_add(len).min(self.size);
        let mut out = Vec::new();
        let mut cur = start;
        let mut cur_perm = self.get(start);
        for (&k, &p) in self.points.range((start + 1)..end) {
            out.push((cur, k, cur_perm));
            cur = k;
            cur_perm = p;
        }
        if cur < end {
            out.push((cur, end, cur_perm));
        }
        out
    }

    /// Set the permission for every byte in `[start, start + len)` to `perm`, coalescing adjacent runs.
    pub fn set_range(&mut self, start: usize, len: usize, perm: Permission) {
        if len == 0 || start >= self.size {
            return;
        }
        let end = start.saturating_add(len).min(self.size);
        let after_perm = if end < self.size { Some(self.get(end)) } else { None };
        let to_remove: Vec<usize> = self.points.range(start..end).map(|(&k, _)| k).collect();
        for k in to_remove {
            self.points.remove(&k);
        }
        self.points.insert(start, perm);
        if let Some(ap) = after_perm {
            self.points.entry(end).or_insert(ap);
        }
        // Coalesce at `start` with predecessor.
        if start > 0 {
            if let Some((_, &prev_perm)) = self.points.range(..start).next_back() {
                if prev_perm == perm {
                    self.points.remove(&start);
                }
            }
        }
        // Coalesce at `end` with predecessor.
        if end < self.size {
            if let Some(&end_perm) = self.points.get(&end) {
                if let Some((_, &prev_perm)) = self.points.range(..end).next_back() {
                    if prev_perm == end_perm {
                        self.points.remove(&end);
                    }
                }
            }
        }
    }

    /// Clear `conflicted` on any `Reserved { conflicted: true }` bytes in `[start, end)`.
    fn clear_conflicted(&mut self, start: usize, end: usize) {
        if start >= end || start >= self.size {
            return;
        }
        let runs = self.ranges_in(start, end - start);
        for (s, e, p) in runs {
            if p == (Permission::Reserved { conflicted: true }) {
                self.set_range(s, e - s, Permission::Reserved { conflicted: false });
            }
        }
    }
}

/// A node in an allocation's Tree Borrows hierarchy.
#[derive(Debug, Clone)]
pub struct BorrowNode {
    pub tag: TagId,
    pub parent: Option<TagId>,
    pub kind: BorrowKind,
    /// Whether this tag allows interior mutability (`UnsafeCell` / raw pointer).
    pub is_interior_mut: bool,
    /// Active function-call protectors on this tag.
    /// `None` protects the whole allocation; `Some((start, end))` protects byte range `[start, end)`.
    pub protectors: Vec<Option<(usize, usize)>>,
    /// Per-byte permission state across `[0, alloc_size)`.
    pub perms: BytePermMap,
    /// Bytecode location where this borrow tag was created.
    pub created_loc: Location,
    /// Tag that most recently invalidated (disabled/froze/conflicted) this node, for diagnostics.
    pub last_invalidated_by: Option<TagId>,
}

impl BorrowNode {
    pub fn is_protected(&self) -> bool {
        !self.protectors.is_empty()
    }

    /// Return whether any active protector covers any byte in `[start, end)`.
    pub fn is_protected_in(&self, start: usize, end: usize) -> bool {
        if start >= end {
            return false;
        }
        self.protectors.iter().any(|p| match p {
            None => true,
            Some((ps, pe)) => ps.max(&start) < pe.min(&end),
        })
    }

    /// Compute the sub-intervals of `[start, end)` covered by at least one active protector.
    fn protected_intersections(&self, start: usize, end: usize) -> Vec<(usize, usize)> {
        if start >= end || self.protectors.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for p in &self.protectors {
            match p {
                None => return vec![(start, end)],
                Some((ps, pe)) => {
                    let s = (*ps).max(start);
                    let e = (*pe).min(end);
                    if s < e {
                        out.push((s, e));
                    }
                }
            }
        }
        out
    }
}

/// Per-allocation Tree Borrows state machine tracking parent-child tag relationships,
/// per-byte permissions, and active function-call protectors.
#[derive(Debug, Clone)]
pub struct BorrowTree {
    alloc_id: AllocId,
    alloc_size: usize,
    root: TagId,
    nodes: BTreeMap<TagId, BorrowNode>,
}

impl BorrowTree {
    /// Create a new borrow tree for `alloc_id` of `alloc_size` bytes with root tag `Root(alloc_id)`.
    pub fn new(alloc_id: AllocId, alloc_size: usize, loc: Location) -> Self {
        let root = TagId::Root(alloc_id);
        let mut nodes = BTreeMap::new();
        nodes.insert(
            root,
            BorrowNode {
                tag: root,
                parent: None,
                kind: BorrowKind::Root,
                is_interior_mut: false,
                protectors: Vec::new(),
                perms: BytePermMap::new(alloc_size, Permission::Active),
                created_loc: loc,
                last_invalidated_by: None,
            },
        );
        Self { alloc_id, alloc_size, root, nodes }
    }

    pub fn root_tag(&self) -> TagId {
        self.root
    }

    pub fn alloc_size(&self) -> usize {
        self.alloc_size
    }

    pub fn node(&self, tag: TagId) -> Option<&BorrowNode> {
        self.nodes.get(&tag)
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Query the current permission of `tag` at byte offset `offset`.
    pub fn perm_at(&self, tag: TagId, offset: usize) -> Option<Permission> {
        self.nodes.get(&tag).map(|n| n.perms.get(offset))
    }

    /// Collect the ancestor chain `[tag, parent, ..., root]`, or `None` if `tag` is unknown.
    pub fn ancestors(&self, tag: TagId) -> Option<Vec<TagId>> {
        let mut chain = Vec::new();
        let mut cur = Some(tag);
        while let Some(t) = cur {
            let node = self.nodes.get(&t)?;
            chain.push(t);
            cur = node.parent;
        }
        Some(chain)
    }

    /// Spawn a child tag under `parent` with the initial per-byte permission for `kind`.
    pub fn add_child(
        &mut self,
        parent: TagId,
        child: TagId,
        kind: BorrowKind,
        loc: Location,
    ) -> Result<(), MiriError> {
        if !self.nodes.contains_key(&parent) {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Borrow,
                addr: 0,
                expected_alloc: Some(self.alloc_id),
                target_alloc: Some(self.alloc_id),
                reason: format!("unknown parent borrow tag {parent} in {}", self.alloc_id),
                loc,
            });
        }
        let (init_perm, is_interior_mut) = match kind {
            BorrowKind::Root => (Permission::Active, false),
            BorrowKind::Shared => (Permission::Frozen, false),
            BorrowKind::Mut => (Permission::Reserved { conflicted: false }, false),
            BorrowKind::InteriorMut | BorrowKind::Raw => (Permission::Reserved { conflicted: false }, true),
        };
        self.nodes.insert(
            child,
            BorrowNode {
                tag: child,
                parent: Some(parent),
                kind,
                is_interior_mut,
                protectors: Vec::new(),
                perms: BytePermMap::new(self.alloc_size, init_perm),
                created_loc: loc,
                last_invalidated_by: None,
            },
        );
        Ok(())
    }

    /// Attach a function-call protector to `tag` covering `range` (`None` = whole allocation).
    pub fn protect(
        &mut self,
        tag: TagId,
        range: Option<(usize, usize)>,
        loc: &Location,
    ) -> Result<(), MiriError> {
        let Some(node) = self.nodes.get_mut(&tag) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Borrow,
                addr: 0,
                expected_alloc: Some(self.alloc_id),
                target_alloc: Some(self.alloc_id),
                reason: format!("cannot protect unknown tag {tag} in {}", self.alloc_id),
                loc: loc.clone(),
            });
        };
        node.protectors.push(range);
        Ok(())
    }

    /// Remove one matching protector from `tag`, clearing `conflicted` on unprotected bytes.
    pub fn unprotect(&mut self, tag: TagId, range: Option<(usize, usize)>) {
        let Some(node) = self.nodes.get_mut(&tag) else {
            return;
        };
        if let Some(pos) = node.protectors.iter().rposition(|p| *p == range) {
            node.protectors.remove(pos);
        }
        if node.protectors.is_empty() {
            node.perms.clear_conflicted(0, self.alloc_size);
        } else if let Some((s, e)) = range {
            // Clear conflicted only if no remaining protector covers `[s, e)`.
            if !node.is_protected_in(s, e) {
                node.perms.clear_conflicted(s, e);
            }
        }
    }

    /// Check that `tag` (and all its ancestors) are not `Disabled` at `offset` (used by `Deref`).
    pub fn check_not_disabled(
        &self,
        tag: TagId,
        offset: usize,
        access: AccessKind,
        loc: &Location,
    ) -> Result<(), MiriError> {
        let Some(ancestors) = self.ancestors(tag) else {
            return Err(MiriError::InvalidProvenance {
                access,
                addr: 0,
                expected_alloc: Some(self.alloc_id),
                target_alloc: Some(self.alloc_id),
                reason: format!("unknown borrow tag {tag} in {}", self.alloc_id),
                loc: loc.clone(),
            });
        };
        if self.alloc_size == 0 || offset >= self.alloc_size {
            return Ok(());
        }
        for anc in ancestors {
            let node = &self.nodes[&anc];
            if node.perms.get(offset) == Permission::Disabled {
                return Err(MiriError::AliasingViolation {
                    alloc_id: self.alloc_id,
                    tag,
                    conflicting_tag: node.last_invalidated_by,
                    access,
                    offset,
                    access_size: 1,
                    permission: Permission::Disabled,
                    protected: node.is_protected_in(offset, offset + 1),
                    reason: if anc == tag {
                        format!("use of invalidated (Disabled) tag {tag}")
                    } else {
                        format!("use of tag {tag} whose ancestor {anc} is invalidated (Disabled)")
                    },
                    loc: loc.clone(),
                });
            }
        }
        Ok(())
    }

    /// Verify that no protected tag is active on this allocation before deallocation.
    pub fn check_no_protected_on_dealloc(
        &self,
        accessor: TagId,
        access: AccessKind,
        loc: &Location,
    ) -> Result<(), MiriError> {
        for node in self.nodes.values() {
            if node.is_protected() {
                let offset = node
                    .protectors
                    .iter()
                    .find_map(|p| p.map(|(s, _)| s))
                    .unwrap_or(0);
                let perm = if self.alloc_size > 0 {
                    node.perms.get(offset.min(self.alloc_size - 1))
                } else {
                    Permission::Active
                };
                return Err(MiriError::AliasingViolation {
                    alloc_id: self.alloc_id,
                    tag: accessor,
                    conflicting_tag: Some(node.tag),
                    access,
                    offset,
                    access_size: self.alloc_size,
                    permission: perm,
                    protected: true,
                    reason: format!(
                        "protector violation: cannot deallocate {} while protected {} reference {} is still live",
                        self.alloc_id, node.kind, node.tag
                    ),
                    loc: loc.clone(),
                });
            }
        }
        Ok(())
    }

    /// Validate and apply a Tree Borrows read (`is_write = false`) or write (`is_write = true`)
    /// through `accessor` over byte range `[offset, offset + len)`.
    ///
    /// Performs validation atomically before mutating any state so a rejected UB access
    /// leaves the borrow tree untouched.
    pub fn access(
        &mut self,
        accessor: TagId,
        offset: usize,
        len: usize,
        is_write: bool,
        access: AccessKind,
        loc: &Location,
    ) -> Result<(), MiriError> {
        let Some(ancestors) = self.ancestors(accessor) else {
            return Err(MiriError::InvalidProvenance {
                access,
                addr: 0,
                expected_alloc: Some(self.alloc_id),
                target_alloc: Some(self.alloc_id),
                reason: format!("unknown borrow tag {accessor} in {}", self.alloc_id),
                loc: loc.clone(),
            });
        };
        if len == 0 || self.alloc_size == 0 {
            return Ok(());
        }

        // Scheduled updates: (tag, start, len, new_perm, optional_invalidated_by)
        let mut updates: Vec<(TagId, usize, usize, Permission, Option<TagId>)> = Vec::new();

        // Phase 1: Child access checks & transitions along the ancestor chain [accessor .. root].
        for &anc_tag in &ancestors {
            let node = &self.nodes[&anc_tag];
            for (sub_start, sub_end, perm) in node.perms.ranges_in(offset, len) {
                let sub_len = sub_end - sub_start;
                if !is_write {
                    // Child Read
                    if perm == Permission::Disabled {
                        return Err(MiriError::AliasingViolation {
                            alloc_id: self.alloc_id,
                            tag: accessor,
                            conflicting_tag: node.last_invalidated_by,
                            access,
                            offset: sub_start,
                            access_size: len,
                            permission: perm,
                            protected: node.is_protected_in(sub_start, sub_end),
                            reason: if anc_tag == accessor {
                                format!("read through invalidated (Disabled) tag {accessor}")
                            } else {
                                format!("read through {accessor} whose ancestor {anc_tag} is invalidated (Disabled)")
                            },
                            loc: loc.clone(),
                        });
                    }
                } else {
                    // Child Write
                    match perm {
                        Permission::Disabled => {
                            return Err(MiriError::AliasingViolation {
                                alloc_id: self.alloc_id,
                                tag: accessor,
                                conflicting_tag: node.last_invalidated_by,
                                access,
                                offset: sub_start,
                                access_size: len,
                                permission: perm,
                                protected: node.is_protected_in(sub_start, sub_end),
                                reason: if anc_tag == accessor {
                                    format!("write through invalidated (Disabled) tag {accessor}")
                                } else {
                                    format!("write through {accessor} whose ancestor {anc_tag} is invalidated (Disabled)")
                                },
                                loc: loc.clone(),
                            });
                        }
                        Permission::Frozen => {
                            if node.kind == BorrowKind::Shared {
                                return Err(MiriError::WriteThroughSharedRef {
                                    alloc_id: self.alloc_id,
                                    tag: accessor,
                                    shared_tag: anc_tag,
                                    access,
                                    offset: sub_start,
                                    access_size: len,
                                    reason: if anc_tag == accessor {
                                        format!("cannot write through immutable shared reference {accessor}")
                                    } else {
                                        format!("cannot write through {accessor} derived from immutable shared reference {anc_tag}")
                                    },
                                    loc: loc.clone(),
                                });
                            } else {
                                return Err(MiriError::AliasingViolation {
                                    alloc_id: self.alloc_id,
                                    tag: accessor,
                                    conflicting_tag: node.last_invalidated_by,
                                    access,
                                    offset: sub_start,
                                    access_size: len,
                                    permission: perm,
                                    protected: node.is_protected_in(sub_start, sub_end),
                                    reason: format!(
                                        "write through {} which was demoted to Frozen by a prior foreign read",
                                        anc_tag
                                    ),
                                    loc: loc.clone(),
                                });
                            }
                        }
                        Permission::Reserved { conflicted } => {
                            if !node.is_interior_mut
                                && conflicted
                                && node.is_protected_in(sub_start, sub_end)
                            {
                                return Err(MiriError::AliasingViolation {
                                    alloc_id: self.alloc_id,
                                    tag: accessor,
                                    conflicting_tag: node.last_invalidated_by,
                                    access,
                                    offset: sub_start,
                                    access_size: len,
                                    permission: perm,
                                    protected: true,
                                    reason: format!(
                                        "protector violation: protected {} reference {} observed a foreign read before writing",
                                        node.kind, anc_tag
                                    ),
                                    loc: loc.clone(),
                                });
                            }
                            if !node.is_interior_mut {
                                updates.push((anc_tag, sub_start, sub_len, Permission::Active, None));
                            }
                        }
                        Permission::Active => {}
                    }
                }
            }
        }

        // Phase 2: Foreign access checks & transitions for all nodes NOT in `ancestors`
        // (siblings, cousins, and strict descendants of `accessor`).
        for (&node_tag, node) in &self.nodes {
            if ancestors.contains(&node_tag) {
                continue;
            }
            for (sub_start, sub_end, perm) in node.perms.ranges_in(offset, len) {
                let sub_len = sub_end - sub_start;
                if !is_write {
                    // Foreign Read
                    match perm {
                        Permission::Disabled | Permission::Frozen => {}
                        Permission::Reserved { conflicted } => {
                            if !node.is_interior_mut && !conflicted {
                                for (ps, pe) in node.protected_intersections(sub_start, sub_end) {
                                    updates.push((
                                        node_tag,
                                        ps,
                                        pe - ps,
                                        Permission::Reserved { conflicted: true },
                                        Some(accessor),
                                    ));
                                }
                            }
                        }
                        Permission::Active => {
                            if node.is_protected_in(sub_start, sub_end) {
                                return Err(MiriError::AliasingViolation {
                                    alloc_id: self.alloc_id,
                                    tag: accessor,
                                    conflicting_tag: Some(node_tag),
                                    access,
                                    offset: sub_start,
                                    access_size: len,
                                    permission: perm,
                                    protected: true,
                                    reason: format!(
                                        "protector violation: foreign read via {accessor} conflicts with protected Active {} reference {node_tag}",
                                        node.kind
                                    ),
                                    loc: loc.clone(),
                                });
                            }
                            updates.push((
                                node_tag,
                                sub_start,
                                sub_len,
                                Permission::Frozen,
                                Some(accessor),
                            ));
                        }
                    }
                } else {
                    // Foreign Write
                    match perm {
                        Permission::Disabled => {}
                        Permission::Reserved { .. } if node.is_interior_mut => {
                            // Interior-mutable / raw `Reserved` tags permit aliasing writes through
                            // sibling raw/UnsafeCell pointers without invalidating each other.
                        }
                        Permission::Reserved { .. } | Permission::Active | Permission::Frozen => {
                            if node.is_protected_in(sub_start, sub_end) {
                                return Err(MiriError::AliasingViolation {
                                    alloc_id: self.alloc_id,
                                    tag: accessor,
                                    conflicting_tag: Some(node_tag),
                                    access,
                                    offset: sub_start,
                                    access_size: len,
                                    permission: perm,
                                    protected: true,
                                    reason: format!(
                                        "protector violation: foreign write via {accessor} invalidates protected {} reference {node_tag}",
                                        node.kind
                                    ),
                                    loc: loc.clone(),
                                });
                            }
                            updates.push((
                                node_tag,
                                sub_start,
                                sub_len,
                                Permission::Disabled,
                                Some(accessor),
                            ));
                        }
                    }
                }
            }
        }

        // Phase 3: Commit all validated state transitions.
        for (tag, start, rlen, new_perm, inv_by) in updates {
            let node = self.nodes.get_mut(&tag).unwrap();
            node.perms.set_range(start, rlen, new_perm);
            if let Some(by) = inv_by {
                node.last_invalidated_by = Some(by);
            }
        }

        Ok(())
    }
}

// ---------------------------------------------------------------- allocation table

/// Virtual address base for byte-addressed allocations (above cell indices).
const VIRT_BASE: u64 = 1u64 << 40;
/// Guard gap between distinct virtual allocations so adjacent OOB never aliases another block.
const GUARD_GAP: u64 = 4096;

/// Metadata and storage for a single Miri-tracked allocation.
#[derive(Debug, Clone)]
pub struct AllocRecord {
    pub id: AllocId,
    pub kind: AllocKind,
    pub base: u64,
    pub size: usize,
    pub align: usize,
    pub live: bool,
    pub is_value_cell: bool,
    pub bytes: Vec<u8>,
    pub init: InitMask,
    pub prov_map: Vec<Option<Provenance>>,
    pub borrow_tree: BorrowTree,
    pub cell_val: Option<MiriValue>,
    pub alloc_loc: Location,
    pub free_loc: Option<Location>,
}

/// Core Miri memory & provenance checker.
///
/// Can be driven directly through its Rust API or automatically by [`run_miri`].
#[derive(Debug)]
pub struct MiriChecker {
    config: MiriConfig,
    next_alloc_id: u64,
    next_tag_id: u64,
    next_virt_addr: u64,
    next_cell_addr: u64,
    allocs: BTreeMap<AllocId, AllocRecord>,
    /// Index of byte-addressed allocation ranges `(base -> AllocId)` for cross-allocation detection.
    addr_index: BTreeMap<u64, AllocId>,
    /// Held values stored by handle ID (1-based) in memory (`Lay::Held` / `Boxed` / `Callable`).
    held_values: Vec<MiriValue>,
    total_allocs: u64,
    total_frees: u64,
    total_retags: u64,
}

impl Default for MiriChecker {
    fn default() -> Self {
        Self::new(MiriConfig::default())
    }
}

impl MiriChecker {
    /// Construct a new Miri checker with the given configuration.
    pub fn new(config: MiriConfig) -> Self {
        Self {
            config,
            next_alloc_id: 1,
            next_tag_id: 1,
            next_virt_addr: VIRT_BASE,
            next_cell_addr: 0,
            allocs: BTreeMap::new(),
            addr_index: BTreeMap::new(),
            held_values: Vec::new(),
            total_allocs: 0,
            total_frees: 0,
            total_retags: 0,
        }
    }

    pub fn config(&self) -> &MiriConfig {
        &self.config
    }

    pub fn get_alloc(&self, id: AllocId) -> Option<&AllocRecord> {
        self.allocs.get(&id)
    }

    pub fn stats(&self) -> MiriStats {
        let mut live_heap_allocs = 0usize;
        let mut live_heap_bytes = 0usize;
        for rec in self.allocs.values() {
            if rec.kind == AllocKind::Heap && rec.live {
                live_heap_allocs += 1;
                live_heap_bytes += rec.size;
            }
        }
        MiriStats {
            steps: 0,
            total_allocs: self.total_allocs,
            total_frees: self.total_frees,
            total_retags: self.total_retags,
            live_heap_allocs,
            live_heap_bytes,
        }
    }

    fn validate_layout(size: i128, align: i128, loc: &Location) -> Result<(usize, usize), MiriError> {
        if size < 0 {
            return Err(MiriError::InvalidLayout {
                size,
                align,
                reason: "allocation size cannot be negative".into(),
                loc: loc.clone(),
            });
        }
        if align <= 0 {
            return Err(MiriError::InvalidLayout {
                size,
                align,
                reason: "allocation alignment must be positive".into(),
                loc: loc.clone(),
            });
        }
        let Ok(align_usize) = usize::try_from(align) else {
            return Err(MiriError::InvalidLayout {
                size,
                align,
                reason: "allocation alignment overflows usize".into(),
                loc: loc.clone(),
            });
        };
        if !align_usize.is_power_of_two() {
            return Err(MiriError::InvalidLayout {
                size,
                align,
                reason: "allocation alignment must be a power of two".into(),
                loc: loc.clone(),
            });
        }
        let Ok(size_usize) = usize::try_from(size) else {
            return Err(MiriError::InvalidLayout {
                size,
                align,
                reason: "allocation size overflows usize".into(),
                loc: loc.clone(),
            });
        };
        Ok((size_usize, align_usize))
    }

    fn alloc_bytes_internal(
        &mut self,
        kind: AllocKind,
        size: usize,
        align: usize,
        initialized: bool,
        loc: Location,
    ) -> MiriPointer {
        let id = AllocId(self.next_alloc_id);
        self.next_alloc_id += 1;

        let align_u64 = (align.max(1)) as u64;
        let rem = self.next_virt_addr % align_u64;
        let base = if rem == 0 { self.next_virt_addr } else { self.next_virt_addr + (align_u64 - rem) };
        let span = (size.max(1)) as u64;
        self.next_virt_addr = base.saturating_add(span).saturating_add(GUARD_GAP);

        let rec = AllocRecord {
            id,
            kind,
            base,
            size,
            align,
            live: true,
            is_value_cell: false,
            bytes: vec![0u8; size],
            init: InitMask::new(size, initialized),
            prov_map: vec![None; size],
            borrow_tree: BorrowTree::new(id, size, loc.clone()),
            cell_val: None,
            alloc_loc: loc,
            free_loc: None,
        };
        self.allocs.insert(id, rec);
        self.addr_index.insert(base, id);
        self.total_allocs += 1;
        MiriPointer::new(base, id)
    }

    /// Allocate a heap block (`zeroed = true` initializes all bytes; `false` leaves them uninitialized).
    pub fn alloc_heap(&mut self, size: usize, align: usize, zeroed: bool, loc: Location) -> Result<MiriPointer, MiriError> {
        let (size, align) = Self::validate_layout(size as i128, align as i128, &loc)?;
        Ok(self.alloc_bytes_internal(AllocKind::Heap, size, align, zeroed, loc))
    }

    /// Allocate a heap block using raw `i128` size/align operands from bytecode.
    pub fn alloc_heap_raw(&mut self, size: i128, align: i128, zeroed: bool, loc: Location) -> Result<MiriPointer, MiriError> {
        let (size, align) = Self::validate_layout(size, align, &loc)?;
        Ok(self.alloc_bytes_internal(AllocKind::Heap, size, align, zeroed, loc))
    }

    /// Allocate a laid-out scoped cell (initially uninitialized until `lay_write` populates fields).
    pub fn alloc_cell_bytes(&mut self, size: usize, align: usize, loc: Location) -> Result<MiriPointer, MiriError> {
        let (size, align) = Self::validate_layout(size as i128, align.max(1) as i128, &loc)?;
        Ok(self.alloc_bytes_internal(AllocKind::Cell, size, align, false, loc))
    }

    /// Allocate a value cell (`Instr::Cell { lay: None }`). Passing `None` creates an uninitialized slot.
    pub fn alloc_cell_value(&mut self, val: Option<MiriValue>, loc: Location) -> MiriPointer {
        let id = AllocId(self.next_alloc_id);
        self.next_alloc_id += 1;
        let base = self.next_cell_addr;
        self.next_cell_addr += 1;
        let initialized = val.is_some();
        let rec = AllocRecord {
            id,
            kind: AllocKind::Cell,
            base,
            size: 1,
            align: 1,
            live: true,
            is_value_cell: true,
            bytes: Vec::new(),
            init: InitMask::new(1, initialized),
            prov_map: Vec::new(),
            borrow_tree: BorrowTree::new(id, 1, loc.clone()),
            cell_val: val,
            alloc_loc: loc,
            free_loc: None,
        };
        self.allocs.insert(id, rec);
        self.total_allocs += 1;
        MiriPointer::new(base, id)
    }

    /// Allocate an immutable/static program block initialized with `data`.
    pub fn alloc_static(&mut self, data: &[u8], loc: Location) -> MiriPointer {
        let ptr = self.alloc_bytes_internal(AllocKind::Static, data.len(), 1, true, loc);
        let id = ptr.prov.unwrap().alloc_id;
        let rec = self.allocs.get_mut(&id).unwrap();
        rec.bytes.copy_from_slice(data);
        ptr
    }

    /// Find which byte-addressed allocation (if any) contains `addr`.
    fn find_alloc_containing(&self, addr: u64) -> Option<AllocId> {
        let (&base, &id) = self.addr_index.range(..=addr).next_back()?;
        let rec = self.allocs.get(&id)?;
        let span = rec.size.max(1) as u64;
        if addr >= base && addr < base.saturating_add(span) {
            Some(id)
        } else {
            None
        }
    }

    /// Validate provenance, liveness, bounds, and alignment for a byte-addressed access.
    /// Returns `(AllocId, byte_offset)` on success.
    fn check_byte_access(
        &self,
        ptr: MiriPointer,
        access_size: usize,
        required_align: usize,
        access: AccessKind,
        loc: &Location,
    ) -> Result<(AllocId, usize), MiriError> {
        let Some(prov) = ptr.prov else {
            let target = self.find_alloc_containing(ptr.addr);
            let reason = if ptr.addr == 0 {
                "null pointer has no provenance".into()
            } else {
                "forged integer address has no provenance".into()
            };
            return Err(MiriError::InvalidProvenance {
                access,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: target,
                reason,
                loc: loc.clone(),
            });
        };

        let Some(rec) = self.allocs.get(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("unknown allocation {}", prov.alloc_id),
                loc: loc.clone(),
            });
        };

        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc: loc.clone(),
            });
        }

        if rec.is_value_cell {
            return Err(MiriError::InvalidProvenance {
                access,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(rec.id),
                target_alloc: None,
                reason: "byte-level access on a non-laid-out value cell".into(),
                loc: loc.clone(),
            });
        }

        // Check bounds [base, base + size).
        let alloc_end = rec.base.saturating_add(rec.size as u64);
        let access_end = ptr.addr.checked_add(access_size as u64);
        let in_bounds = if access_size == 0 {
            ptr.addr >= rec.base && ptr.addr <= alloc_end
        } else {
            ptr.addr >= rec.base && access_end.is_some_and(|end| end <= alloc_end)
        };

        if !in_bounds {
            // Check if the address actually lands in a *different* allocation -> cross-allocation provenance violation!
            if let Some(other_id) = self.find_alloc_containing(ptr.addr) {
                if other_id != rec.id {
                    return Err(MiriError::InvalidProvenance {
                        access,
                        addr: i128::from(ptr.addr),
                        expected_alloc: Some(rec.id),
                        target_alloc: Some(other_id),
                        reason: format!(
                            "pointer with provenance {} cannot access address belonging to {}",
                            rec.id, other_id
                        ),
                        loc: loc.clone(),
                    });
                }
            }
            return Err(MiriError::OutOfBounds {
                alloc_id: Some(rec.id),
                access,
                addr: i128::from(ptr.addr),
                access_size,
                alloc_base: rec.base,
                alloc_size: rec.size,
                loc: loc.clone(),
            });
        }

        // Check alignment.
        let req_align = required_align.max(1);
        if ptr.addr % (req_align as u64) != 0 {
            return Err(MiriError::UnalignedAccess {
                alloc_id: rec.id,
                access,
                addr: ptr.addr,
                required_align: req_align,
                loc: loc.clone(),
            });
        }

        let offset = (ptr.addr - rec.base) as usize;
        Ok((rec.id, offset))
    }

    /// Retag `ptr` by spawning a child tag of `kind` in its allocation's [`BorrowTree`].
    ///
    /// For reference kinds (`Shared`, `Mut`, `InteriorMut`), performs an implicit Tree Borrows
    /// read on the parent tag over `[offset, offset + len)` (when `range_len` is `Some(len)` or
    /// when retagging a value cell) so retagging through a `Disabled` parent or conflicting with
    /// a protected `Active` `&mut` is caught immediately.
    pub fn retag(
        &mut self,
        ptr: MiriPointer,
        kind: BorrowKind,
        range_len: Option<usize>,
        loc: Location,
    ) -> Result<MiriPointer, MiriError> {
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Borrow,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: self.find_alloc_containing(ptr.addr),
                reason: "cannot retag pointer without provenance".into(),
                loc,
            });
        };
        let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Borrow,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("cannot retag unknown allocation {}", prov.alloc_id),
                loc,
            });
        };
        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access: AccessKind::Borrow,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc,
            });
        }
        if !self.config.tree_borrows {
            return Ok(ptr);
        }

        let offset = if rec.is_value_cell {
            0
        } else if ptr.addr >= rec.base && ptr.addr <= rec.base.saturating_add(rec.size as u64) {
            (ptr.addr - rec.base) as usize
        } else {
            return Err(MiriError::OutOfBounds {
                alloc_id: Some(rec.id),
                access: AccessKind::Borrow,
                addr: i128::from(ptr.addr),
                access_size: range_len.unwrap_or(1),
                alloc_base: rec.base,
                alloc_size: rec.size,
                loc,
            });
        };

        // Reference retags perform a Tree Borrows read on the parent tag over the retagged range.
        if !matches!(kind, BorrowKind::Raw) {
            let read_len = if rec.is_value_cell {
                1
            } else {
                range_len
                    .unwrap_or_else(|| rec.size.saturating_sub(offset))
                    .min(rec.size.saturating_sub(offset))
            };
            if read_len > 0 {
                rec.borrow_tree.access(
                    prov.tag,
                    offset,
                    read_len,
                    false,
                    AccessKind::Borrow,
                    &loc,
                )?;
            }
        }

        let child_tag = TagId::Derived(self.next_tag_id);
        self.next_tag_id += 1;
        rec.borrow_tree.add_child(prov.tag, child_tag, kind, loc)?;
        self.total_retags += 1;

        let is_interior_mut = matches!(kind, BorrowKind::InteriorMut | BorrowKind::Raw);
        Ok(MiriPointer::with_prov(
            ptr.addr,
            Provenance::derived(prov.alloc_id, child_tag, is_interior_mut),
        ))
    }

    /// Derive a shared `&T` (`Frozen`) borrow tag from `ptr`.
    pub fn retag_shared(
        &mut self,
        ptr: MiriPointer,
        range_len: Option<usize>,
        loc: Location,
    ) -> Result<MiriPointer, MiriError> {
        self.retag(ptr, BorrowKind::Shared, range_len, loc)
    }

    /// Derive a mutable `&mut T` (`Reserved`) borrow tag from `ptr`.
    pub fn retag_mut(
        &mut self,
        ptr: MiriPointer,
        range_len: Option<usize>,
        loc: Location,
    ) -> Result<MiriPointer, MiriError> {
        self.retag(ptr, BorrowKind::Mut, range_len, loc)
    }

    /// Derive an interior-mutable `&UnsafeCell<T>` (`Reserved`, `is_interior_mut = true`) tag from `ptr`.
    pub fn retag_interior_mut(
        &mut self,
        ptr: MiriPointer,
        range_len: Option<usize>,
        loc: Location,
    ) -> Result<MiriPointer, MiriError> {
        self.retag(ptr, BorrowKind::InteriorMut, range_len, loc)
    }

    /// Derive a raw pointer `*mut T` / `*const T` (`Reserved`, `is_interior_mut = true`) child tag from `ptr`.
    pub fn retag_raw(&mut self, ptr: MiriPointer, loc: Location) -> Result<MiriPointer, MiriError> {
        self.retag(ptr, BorrowKind::Raw, Some(0), loc)
    }

    /// Attach a Tree Borrows function-call protector to `ptr`'s tag covering `[offset, offset + len)`
    /// (or the remainder of the allocation when `range_len` is `None`).
    /// Returns the resolved protected byte range `Option<(usize, usize)>` for matching [`Self::unprotect_tag`].
    pub fn protect_tag(
        &mut self,
        ptr: MiriPointer,
        range_len: Option<usize>,
        loc: &Location,
    ) -> Result<Option<(usize, usize)>, MiriError> {
        if !self.config.tree_borrows {
            return Ok(None);
        }
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Borrow,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: self.find_alloc_containing(ptr.addr),
                reason: "cannot protect pointer without provenance".into(),
                loc: loc.clone(),
            });
        };
        let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Borrow,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("cannot protect unknown allocation {}", prov.alloc_id),
                loc: loc.clone(),
            });
        };
        let range = if rec.is_value_cell {
            Some((0, 1))
        } else if rec.size == 0 {
            Some((0, 0))
        } else {
            let off = ptr.addr.saturating_sub(rec.base) as usize;
            let len = range_len
                .unwrap_or_else(|| rec.size.saturating_sub(off))
                .min(rec.size.saturating_sub(off));
            Some((off, off + len))
        };
        rec.borrow_tree.protect(prov.tag, range, loc)?;
        Ok(range)
    }

    /// Remove a previously installed function-call protector from `(alloc_id, tag)`.
    pub fn unprotect_tag(&mut self, alloc_id: AllocId, tag: TagId, range: Option<(usize, usize)>) {
        if !self.config.tree_borrows {
            return;
        }
        if let Some(rec) = self.allocs.get_mut(&alloc_id) {
            rec.borrow_tree.unprotect(tag, range);
        }
    }

    /// Inspect the current Tree Borrows [`Permission`] for `ptr` at its byte offset.
    pub fn tag_permission(&self, ptr: MiriPointer) -> Option<Permission> {
        let prov = ptr.prov?;
        let rec = self.allocs.get(&prov.alloc_id)?;
        let off = if rec.is_value_cell {
            0
        } else {
            usize::try_from(ptr.addr.checked_sub(rec.base)?).ok()?
        };
        rec.borrow_tree.perm_at(prov.tag, off)
    }

    /// Free a heap allocation. Detects double-free, invalid provenance, interior pointers,
    /// non-heap frees, and Tree Borrows protector/aliasing violations.
    pub fn free_heap(&mut self, ptr: MiriPointer, loc: Location) -> Result<(), MiriError> {
        let Some(prov) = ptr.prov else {
            let target = self.find_alloc_containing(ptr.addr);
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Free,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: target,
                reason: if ptr.addr == 0 {
                    "cannot free null pointer without provenance".into()
                } else {
                    "cannot free forged pointer without provenance".into()
                },
                loc,
            });
        };

        let tree_borrows = self.config.tree_borrows;
        let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Free,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("cannot free unknown allocation {}", prov.alloc_id),
                loc,
            });
        };

        if rec.kind != AllocKind::Heap {
            let kind = rec.kind;
            let id = rec.id;
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Free,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(id),
                target_alloc: Some(id),
                reason: format!("cannot free non-heap allocation {id} of kind {kind}"),
                loc,
            });
        }

        if !rec.live {
            return Err(MiriError::DoubleFree {
                alloc_id: rec.id,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                first_free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc,
            });
        }

        if ptr.addr != rec.base {
            let id = rec.id;
            let base = rec.base;
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Free,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(id),
                target_alloc: self.find_alloc_containing(ptr.addr),
                reason: format!(
                    "cannot free non-base pointer 0x{:016x} (allocation {id} starts at 0x{base:016x})",
                    ptr.addr
                ),
                loc,
            });
        }

        if tree_borrows {
            rec.borrow_tree
                .check_no_protected_on_dealloc(prov.tag, AccessKind::Free, &loc)?;
            let sz = rec.size;
            rec.borrow_tree
                .access(prov.tag, 0, sz, true, AccessKind::Free, &loc)?;
        }

        rec.live = false;
        rec.free_loc = Some(loc);
        self.total_frees += 1;
        Ok(())
    }

    /// Release a scoped cell allocation when its frame exits.
    pub fn release_cell(&mut self, id: AllocId, loc: Location) -> Result<(), MiriError> {
        let tree_borrows = self.config.tree_borrows;
        let Some(rec) = self.allocs.get_mut(&id) else {
            return Ok(());
        };
        if !rec.live {
            return Err(MiriError::DoubleFree {
                alloc_id: rec.id,
                addr: rec.base,
                alloc_loc: rec.alloc_loc.clone(),
                first_free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc,
            });
        }
        if tree_borrows {
            rec.borrow_tree
                .check_no_protected_on_dealloc(TagId::Root(id), AccessKind::Free, &loc)?;
        }
        rec.live = false;
        rec.cell_val = None;
        rec.free_loc = Some(loc);
        self.total_frees += 1;
        Ok(())
    }

    /// Reallocate a heap block, copying bytes, initialization mask, and provenance, and freeing the old block.
    pub fn realloc_heap(
        &mut self,
        ptr: MiriPointer,
        new_size: i128,
        align: i128,
        zero_new: bool,
        loc: Location,
    ) -> Result<MiriPointer, MiriError> {
        let (new_size_usize, align_usize) = Self::validate_layout(new_size, align, &loc)?;

        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Realloc,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: self.find_alloc_containing(ptr.addr),
                reason: "cannot realloc pointer without provenance".into(),
                loc,
            });
        };

        let tree_borrows = self.config.tree_borrows;
        let (old_id, old_size, old_bytes, old_init, old_prov) = {
            let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
                return Err(MiriError::InvalidProvenance {
                    access: AccessKind::Realloc,
                    addr: i128::from(ptr.addr),
                    expected_alloc: Some(prov.alloc_id),
                    target_alloc: None,
                    reason: format!("cannot realloc unknown allocation {}", prov.alloc_id),
                    loc,
                });
            };
            if !rec.live {
                return Err(MiriError::UseAfterFree {
                    alloc_id: rec.id,
                    alloc_kind: rec.kind,
                    access: AccessKind::Realloc,
                    addr: ptr.addr,
                    alloc_loc: rec.alloc_loc.clone(),
                    free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                    loc,
                });
            }
            if rec.kind != AllocKind::Heap {
                return Err(MiriError::InvalidProvenance {
                    access: AccessKind::Realloc,
                    addr: i128::from(ptr.addr),
                    expected_alloc: Some(rec.id),
                    target_alloc: Some(rec.id),
                    reason: format!("cannot realloc non-heap allocation {} of kind {}", rec.id, rec.kind),
                    loc,
                });
            }
            if ptr.addr != rec.base {
                let id = rec.id;
                let base = rec.base;
                return Err(MiriError::InvalidProvenance {
                    access: AccessKind::Realloc,
                    addr: i128::from(ptr.addr),
                    expected_alloc: Some(id),
                    target_alloc: self.find_alloc_containing(ptr.addr),
                    reason: format!(
                        "cannot realloc non-base pointer 0x{:016x} (allocation {id} starts at 0x{base:016x})",
                        ptr.addr
                    ),
                    loc,
                });
            }
            if tree_borrows {
                rec.borrow_tree
                    .check_no_protected_on_dealloc(prov.tag, AccessKind::Realloc, &loc)?;
                let sz = rec.size;
                rec.borrow_tree
                    .access(prov.tag, 0, sz, true, AccessKind::Realloc, &loc)?;
            }
            let copy_len = rec.size.min(new_size_usize);
            (
                rec.id,
                copy_len,
                rec.bytes[..copy_len].to_vec(),
                rec.init.snapshot(0, copy_len),
                rec.prov_map[..copy_len].to_vec(),
            )
        };

        let new_ptr = self.alloc_bytes_internal(AllocKind::Heap, new_size_usize, align_usize, zero_new, loc.clone());
        let new_id = new_ptr.prov.unwrap().alloc_id;
        {
            let new_rec = self.allocs.get_mut(&new_id).unwrap();
            new_rec.bytes[..old_size].copy_from_slice(&old_bytes);
            new_rec.init.apply_snapshot(0, &old_init);
            new_rec.prov_map[..old_size].copy_from_slice(&old_prov);
        }
        {
            let old_rec = self.allocs.get_mut(&old_id).unwrap();
            old_rec.live = false;
            old_rec.free_loc = Some(loc);
            self.total_frees += 1;
        }
        Ok(new_ptr)
    }

    /// Checked pointer offset (`MemOp::Offset` / `ptr_offset`).
    pub fn ptr_offset(&self, ptr: MiriPointer, delta: i128, loc: Location) -> Result<MiriPointer, MiriError> {
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Offset,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: self.find_alloc_containing(ptr.addr),
                reason: "pointer arithmetic on pointer without provenance".into(),
                loc,
            });
        };
        let Some(rec) = self.allocs.get(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Offset,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("unknown allocation {}", prov.alloc_id),
                loc,
            });
        };
        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access: AccessKind::Offset,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc,
            });
        }

        // Interpret 64-bit two's complement negative offsets passed as u64-in-i128.
        let signed_delta = if delta > i128::from(i64::MAX) && delta <= i128::from(u64::MAX) {
            i128::from(delta as i64)
        } else {
            delta
        };

        let new_addr = i128::from(ptr.addr) + signed_delta;
        let base_i128 = i128::from(rec.base);
        let end_i128 = base_i128 + rec.size as i128;

        let in_bounds = if rec.size == 0 {
            new_addr == base_i128
        } else if self.config.strict_pointer_offset {
            new_addr >= base_i128 && new_addr < end_i128
        } else {
            new_addr >= base_i128 && new_addr <= end_i128
        };

        if !in_bounds {
            if let Ok(u) = u64::try_from(new_addr) {
                if let Some(other_id) = self.find_alloc_containing(u) {
                    if other_id != rec.id {
                        return Err(MiriError::InvalidProvenance {
                            access: AccessKind::Offset,
                            addr: new_addr,
                            expected_alloc: Some(rec.id),
                            target_alloc: Some(other_id),
                            reason: format!(
                                "pointer arithmetic on {} stepped into distinct allocation {}",
                                rec.id, other_id
                            ),
                            loc,
                        });
                    }
                }
            }
            return Err(MiriError::OutOfBounds {
                alloc_id: Some(rec.id),
                access: AccessKind::Offset,
                addr: new_addr,
                access_size: 1,
                alloc_base: rec.base,
                alloc_size: rec.size,
                loc,
            });
        }

        Ok(MiriPointer { addr: new_addr as u64, prov: Some(prov) })
    }

    /// Validate `MemOp::Deref` on a pointer (and optional base pointer provenance).
    pub fn check_deref(
        &self,
        ptr: MiriPointer,
        base_prov: Option<Provenance>,
        loc: Location,
    ) -> Result<MiriPointer, MiriError> {
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Deref,
                addr: i128::from(ptr.addr),
                expected_alloc: base_prov.map(|p| p.alloc_id),
                target_alloc: self.find_alloc_containing(ptr.addr),
                reason: "cannot dereference pointer without provenance".into(),
                loc,
            });
        };
        if let Some(bp) = base_prov {
            if bp.alloc_id != prov.alloc_id {
                return Err(MiriError::InvalidProvenance {
                    access: AccessKind::Deref,
                    addr: i128::from(ptr.addr),
                    expected_alloc: Some(bp.alloc_id),
                    target_alloc: Some(prov.alloc_id),
                    reason: format!(
                        "deref provenance mismatch: base has {} but address has {}",
                        bp.alloc_id, prov.alloc_id
                    ),
                    loc,
                });
            }
        }
        let Some(rec) = self.allocs.get(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Deref,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("unknown allocation {}", prov.alloc_id),
                loc,
            });
        };
        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access: AccessKind::Deref,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc,
            });
        }
        let alloc_end = rec.base.saturating_add(rec.size as u64);
        let in_bounds = if rec.size == 0 {
            ptr.addr == rec.base
        } else {
            ptr.addr >= rec.base && ptr.addr < alloc_end
        };
        if !in_bounds {
            if let Some(other_id) = self.find_alloc_containing(ptr.addr) {
                if other_id != rec.id {
                    return Err(MiriError::InvalidProvenance {
                        access: AccessKind::Deref,
                        addr: i128::from(ptr.addr),
                        expected_alloc: Some(rec.id),
                        target_alloc: Some(other_id),
                        reason: format!(
                            "cannot dereference pointer with provenance {} into allocation {}",
                            rec.id, other_id
                        ),
                        loc,
                    });
                }
            }
            return Err(MiriError::OutOfBounds {
                alloc_id: Some(rec.id),
                access: AccessKind::Deref,
                addr: i128::from(ptr.addr),
                access_size: 1,
                alloc_base: rec.base,
                alloc_size: rec.size,
                loc,
            });
        }
        if self.config.tree_borrows && rec.size > 0 {
            let offset = (ptr.addr - rec.base) as usize;
            rec.borrow_tree
                .check_not_disabled(prov.tag, offset, AccessKind::Deref, &loc)?;
        }
        Ok(ptr)
    }

    /// Read `len` initialized bytes at `ptr` with required alignment `align`.
    /// Returns the bytes and the consistent pointer provenance (if reading an 8-byte pointer).
    pub fn read_bytes(
        &mut self,
        ptr: MiriPointer,
        len: usize,
        align: usize,
        access: AccessKind,
        loc: Location,
    ) -> Result<(Vec<u8>, Option<Provenance>), MiriError> {
        let (id, off) = self.check_byte_access(ptr, len, align, access, &loc)?;
        let tree_borrows = self.config.tree_borrows;
        let tag = ptr.prov.unwrap().tag;
        let rec = self.allocs.get_mut(&id).unwrap();
        if tree_borrows {
            rec.borrow_tree.access(tag, off, len, false, access, &loc)?;
        }
        if let Some(uninit_off) = rec.init.first_uninit(off, len) {
            return Err(MiriError::UninitializedRead {
                alloc_id: id,
                access,
                offset: off,
                access_size: len,
                first_uninit_offset: uninit_off,
                loc,
            });
        }
        let bytes = rec.bytes[off..off + len].to_vec();
        let prov = if len == 8 {
            let slice = &rec.prov_map[off..off + 8];
            let first = slice[0];
            if first.is_some() && slice.iter().all(|p| *p == first) {
                first
            } else {
                // Check if bytes contain conflicting provenances.
                let mut distinct: Option<Provenance> = None;
                for p in slice.iter().flatten() {
                    match distinct {
                        None => distinct = Some(*p),
                        Some(prev) if prev != *p => {
                            return Err(MiriError::InvalidProvenance {
                                access,
                                addr: i128::from(ptr.addr),
                                expected_alloc: Some(prev.alloc_id),
                                target_alloc: Some(p.alloc_id),
                                reason: format!(
                                    "mixed pointer provenances ({} [{}] and {} [{}]) in 8-byte read",
                                    prev.alloc_id, prev.tag, p.alloc_id, p.tag
                                ),
                                loc,
                            });
                        }
                        _ => {}
                    }
                }
                None
            }
        } else {
            None
        };
        Ok((bytes, prov))
    }

    /// Read an 8-byte held-value handle with Tree Borrows WRITE permission (for in-place held mutation).
    fn read_held_for_write(
        &mut self,
        ptr: MiriPointer,
        loc: Location,
    ) -> Result<u64, MiriError> {
        let (id, off) = self.check_byte_access(ptr, 8, 8, AccessKind::Write, &loc)?;
        let tree_borrows = self.config.tree_borrows;
        let tag = ptr.prov.unwrap().tag;
        let rec = self.allocs.get_mut(&id).unwrap();
        if tree_borrows {
            rec.borrow_tree.access(tag, off, 8, true, AccessKind::Write, &loc)?;
        }
        if let Some(uninit_off) = rec.init.first_uninit(off, 8) {
            return Err(MiriError::UninitializedRead {
                alloc_id: id,
                access: AccessKind::Write,
                offset: off,
                access_size: 8,
                first_uninit_offset: uninit_off,
                loc,
            });
        }
        let bytes: [u8; 8] = rec.bytes[off..off + 8].try_into().unwrap();
        Ok(u64::from_le_bytes(bytes))
    }

    /// Write `data` at `ptr` with required alignment `align`, marking bytes initialized
    /// and recording `prov` across an 8-byte pointer write.
    pub fn write_bytes(
        &mut self,
        ptr: MiriPointer,
        data: &[u8],
        align: usize,
        prov: Option<Provenance>,
        access: AccessKind,
        loc: Location,
    ) -> Result<(), MiriError> {
        let (id, off) = self.check_byte_access(ptr, data.len(), align, access, &loc)?;
        let tree_borrows = self.config.tree_borrows;
        let tag = ptr.prov.unwrap().tag;
        let rec = self.allocs.get_mut(&id).unwrap();
        if tree_borrows {
            rec.borrow_tree.access(tag, off, data.len(), true, access, &loc)?;
        }
        rec.bytes[off..off + data.len()].copy_from_slice(data);
        rec.init.set_range(off, data.len(), true);
        let fill_prov = if data.len() == 8 { prov } else { None };
        for slot in &mut rec.prov_map[off..off + data.len()] {
            *slot = fill_prov;
        }
        Ok(())
    }

    /// Copy `len` bytes from `src` to `dst` (supporting overlap), preserving `InitMask` and provenance.
    pub fn copy_bytes(
        &mut self,
        dst: MiriPointer,
        src: MiriPointer,
        len: usize,
        loc: Location,
    ) -> Result<(), MiriError> {
        let (src_id, src_off) = self.check_byte_access(src, len, 1, AccessKind::CopySrc, &loc)?;
        let (dst_id, dst_off) = self.check_byte_access(dst, len, 1, AccessKind::CopyDst, &loc)?;
        let tree_borrows = self.config.tree_borrows;
        let src_tag = src.prov.unwrap().tag;
        let dst_tag = dst.prov.unwrap().tag;
        if tree_borrows {
            self.allocs
                .get_mut(&src_id)
                .unwrap()
                .borrow_tree
                .access(src_tag, src_off, len, false, AccessKind::CopySrc, &loc)?;
            self.allocs
                .get_mut(&dst_id)
                .unwrap()
                .borrow_tree
                .access(dst_tag, dst_off, len, true, AccessKind::CopyDst, &loc)?;
        }
        let (buf, init_snap, prov_snap) = {
            let src_rec = &self.allocs[&src_id];
            (
                src_rec.bytes[src_off..src_off + len].to_vec(),
                src_rec.init.snapshot(src_off, len),
                src_rec.prov_map[src_off..src_off + len].to_vec(),
            )
        };
        let dst_rec = self.allocs.get_mut(&dst_id).unwrap();
        dst_rec.bytes[dst_off..dst_off + len].copy_from_slice(&buf);
        dst_rec.init.apply_snapshot(dst_off, &init_snap);
        dst_rec.prov_map[dst_off..dst_off + len].copy_from_slice(&prov_snap);
        Ok(())
    }

    /// Compare `len` initialized bytes at `a` and `b`. Returns `true` if equal.
    pub fn compare_bytes(
        &mut self,
        a: MiriPointer,
        b: MiriPointer,
        len: usize,
        loc: Location,
    ) -> Result<bool, MiriError> {
        let (bytes_a, _) = self.read_bytes(a, len, 1, AccessKind::Compare, loc.clone())?;
        let (bytes_b, _) = self.read_bytes(b, len, 1, AccessKind::Compare, loc)?;
        Ok(bytes_a == bytes_b)
    }

    /// Read a value from a value cell (`Instr::Cell { lay: None }`).
    pub fn read_value_cell(&mut self, ptr: MiriPointer, loc: &Location) -> Result<&MiriValue, MiriError> {
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Read,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: None,
                reason: "cell reference has no provenance".into(),
                loc: loc.clone(),
            });
        };
        let tree_borrows = self.config.tree_borrows;
        let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Read,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("unknown cell allocation {}", prov.alloc_id),
                loc: loc.clone(),
            });
        };
        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access: AccessKind::Read,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc: loc.clone(),
            });
        }
        if tree_borrows {
            rec.borrow_tree
                .access(prov.tag, 0, 1, false, AccessKind::Read, loc)?;
        }
        if !rec.init.is_init(0) {
            return Err(MiriError::UninitializedRead {
                alloc_id: rec.id,
                access: AccessKind::Read,
                offset: 0,
                access_size: 1,
                first_uninit_offset: 0,
                loc: loc.clone(),
            });
        }
        let id = rec.id;
        rec.cell_val.as_ref().ok_or_else(|| MiriError::UninitializedRead {
            alloc_id: id,
            access: AccessKind::Read,
            offset: 0,
            access_size: 1,
            first_uninit_offset: 0,
            loc: loc.clone(),
        })
    }

    /// Mutably write a value cell (`Instr::Cell { lay: None }`).
    pub fn write_value_cell(&mut self, ptr: MiriPointer, new_val: MiriValue, loc: &Location) -> Result<Option<MiriValue>, MiriError> {
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Write,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: None,
                reason: "cell reference has no provenance".into(),
                loc: loc.clone(),
            });
        };
        let tree_borrows = self.config.tree_borrows;
        let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access: AccessKind::Write,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("unknown cell allocation {}", prov.alloc_id),
                loc: loc.clone(),
            });
        };
        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access: AccessKind::Write,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc: loc.clone(),
            });
        }
        if tree_borrows {
            rec.borrow_tree
                .access(prov.tag, 0, 1, true, AccessKind::Write, loc)?;
        }
        rec.init.set_init(0, true);
        Ok(rec.cell_val.replace(new_val))
    }

    /// Mutably access an initialized value cell for in-place path update.
    pub fn value_cell_mut(&mut self, ptr: MiriPointer, access: AccessKind, loc: &Location) -> Result<&mut MiriValue, MiriError> {
        let Some(prov) = ptr.prov else {
            return Err(MiriError::InvalidProvenance {
                access,
                addr: i128::from(ptr.addr),
                expected_alloc: None,
                target_alloc: None,
                reason: "cell reference has no provenance".into(),
                loc: loc.clone(),
            });
        };
        let tree_borrows = self.config.tree_borrows;
        let Some(rec) = self.allocs.get_mut(&prov.alloc_id) else {
            return Err(MiriError::InvalidProvenance {
                access,
                addr: i128::from(ptr.addr),
                expected_alloc: Some(prov.alloc_id),
                target_alloc: None,
                reason: format!("unknown cell allocation {}", prov.alloc_id),
                loc: loc.clone(),
            });
        };
        if !rec.live {
            return Err(MiriError::UseAfterFree {
                alloc_id: rec.id,
                alloc_kind: rec.kind,
                access,
                addr: ptr.addr,
                alloc_loc: rec.alloc_loc.clone(),
                free_loc: rec.free_loc.clone().unwrap_or_else(|| Location::synthetic("<unknown>")),
                loc: loc.clone(),
            });
        }
        if tree_borrows {
            rec.borrow_tree.access(prov.tag, 0, 1, true, access, loc)?;
        }
        if !rec.init.is_init(0) {
            return Err(MiriError::UninitializedRead {
                alloc_id: rec.id,
                access,
                offset: 0,
                access_size: 1,
                first_uninit_offset: 0,
                loc: loc.clone(),
            });
        }
        let id = rec.id;
        rec.cell_val.as_mut().ok_or_else(|| MiriError::UninitializedRead {
            alloc_id: id,
            access,
            offset: 0,
            access_size: 1,
            first_uninit_offset: 0,
            loc: loc.clone(),
        })
    }

    /// Check whether a `MiriPointer` points to a value cell vs a byte-addressed allocation.
    fn is_value_cell(&self, ptr: MiriPointer) -> bool {
        ptr.prov
            .and_then(|p| self.allocs.get(&p.alloc_id))
            .is_some_and(|r| r.is_value_cell)
    }

    /// Check for any unfreed live heap allocations at program exit.
    pub fn check_leaks(&self) -> Result<(), MiriError> {
        let mut leaks = Vec::new();
        let mut total_bytes = 0usize;
        for rec in self.allocs.values() {
            if rec.kind == AllocKind::Heap && rec.live {
                total_bytes += rec.size;
                leaks.push(LeakedAlloc {
                    alloc_id: rec.id,
                    size: rec.size,
                    align: rec.align,
                    base: rec.base,
                    alloc_loc: rec.alloc_loc.clone(),
                });
            }
        }
        if !leaks.is_empty() {
            return Err(MiriError::MemoryLeak { leaks, total_bytes });
        }
        Ok(())
    }

    /// Store a held value in Miri's handle table and return its 1-based handle ID.
    fn hold_value(&mut self, v: MiriValue) -> u64 {
        self.held_values.push(v);
        self.held_values.len() as u64
    }

    fn get_held(&self, id: u64, loc: &Location) -> Result<&MiriValue, MiriError> {
        let idx = usize::try_from(id).ok().and_then(|n| n.checked_sub(1));
        idx.and_then(|i| self.held_values.get(i)).ok_or_else(|| MiriError::InvalidProvenance {
            access: AccessKind::Read,
            addr: i128::from(id),
            expected_alloc: None,
            target_alloc: None,
            reason: format!("invalid held value handle {id}"),
            loc: loc.clone(),
        })
    }

    fn get_held_mut(&mut self, id: u64, loc: &Location) -> Result<&mut MiriValue, MiriError> {
        let idx = usize::try_from(id).ok().and_then(|n| n.checked_sub(1));
        idx.and_then(|i| self.held_values.get_mut(i)).ok_or_else(|| MiriError::InvalidProvenance {
            access: AccessKind::Write,
            addr: i128::from(id),
            expected_alloc: None,
            target_alloc: None,
            reason: format!("invalid held value handle {id}"),
            loc: loc.clone(),
        })
    }
}

// ---------------------------------------------------------------- layout helpers

fn lay_align(l: &Lay) -> usize {
    match l {
        Lay::Int(n, _) => (*n).clamp(1, 16),
        Lay::Addr | Lay::Held | Lay::Boxed(_) | Lay::Callable => 8,
        Lay::Nothing => 1,
        Lay::Fields(_, fs) => fs.iter().map(|(_, fl)| lay_align(fl)).max().unwrap_or(1),
        Lay::Tagged(cs) => cs
            .iter()
            .flat_map(|(_, fs)| fs.iter().map(|(_, fl)| lay_align(fl)))
            .max()
            .unwrap_or(1),
    }
}

fn lay_size(l: &Lay) -> Option<usize> {
    match l {
        Lay::Int(n, _) => Some((*n).min(16)),
        Lay::Addr | Lay::Held | Lay::Boxed(_) | Lay::Callable => Some(8),
        Lay::Nothing => Some(0),
        Lay::Fields(_, fs) => {
            let mut max_end = 0usize;
            for (off, fl) in fs {
                max_end = max_end.max(off.saturating_add(lay_size(fl)?));
            }
            Some(max_end)
        }
        Lay::Tagged(cs) => {
            let mut max_end = 1usize;
            for (_, fs) in cs {
                for (off, fl) in fs {
                    max_end = max_end.max(off.saturating_add(lay_size(fl)?));
                }
            }
            Some(max_end)
        }
    }
}

// ---------------------------------------------------------------- Miri VM

struct MiriHandler {
    ret: usize,
    ops: Vec<(u64, usize)>,
    caps: Vec<MiriValue>,
}

enum MiriAfter {
    Yield(MiriValue),
    Invoke { func: usize, caps: Vec<MiriValue>, args: Vec<MiriValue> },
}

enum MiriFrame {
    Ret { code: usize, pc: usize, locals: Vec<MiriValue> },
    Handler { id: u64, handler: Rc<MiriHandler> },
    Label(u64),
    Guard { func: usize, caps: Vec<MiriValue> },
    Cell(AllocId),
    Protector { alloc_id: AllocId, tag: TagId, range: Option<(usize, usize)> },
    Yield(MiriValue),
    Exit { target: Target, after: MiriAfter },
    Block { pc: usize, keep: usize },
    Loop { id: u64, handler: Rc<MiriHandler>, code: usize, pc: usize, keep: usize },
}

impl MiriFrame {
    fn is_target(&self, target: Target) -> bool {
        match (self, target) {
            (MiriFrame::Label(id), Target::Label(wanted)) => *id == wanted,
            (MiriFrame::Handler { id, .. } | MiriFrame::Loop { id, .. }, Target::Handler(wanted)) => {
                *id == wanted
            }
            _ => false,
        }
    }
}

enum MiriStop {
    Halt(MiriValue),
    Error(MiriError),
}

type MiriStep<T> = Result<T, MiriStop>;

struct MiriVm {
    codes: Vec<Vec<Instr>>,
    functions: usize,
    main_idx: usize,
    code: usize,
    pc: usize,
    locals: Vec<MiriValue>,
    frames: Vec<MiriFrame>,
    conts: Vec<Option<Vec<MiriFrame>>>,
    labels: u64,
    checker: MiriChecker,
    static_ptrs: Vec<MiriPointer>,
    names: Vec<String>,
    fn_names: Vec<String>,
    drops: HashMap<usize, usize>,
    shared_cells: Vec<Option<MiriValue>>,
    scopes: HashMap<usize, VecDeque<MiriValue>>,
    input: VecDeque<String>,
    output: Vec<u8>,
    line: String,
    steps: u64,
}

impl MiriVm {
    fn new(program: Program, input: VecDeque<String>, config: MiriConfig) -> Self {
        let mut checker = MiriChecker::new(config);
        let static_ptrs: Vec<MiriPointer> = program
            .statics
            .iter()
            .enumerate()
            .map(|(i, bytes)| checker.alloc_static(bytes, Location::synthetic(format!("<static #{i}>"))))
            .collect();
        let functions = program.codes.len();
        let main_idx = program.main;
        Self {
            codes: program.codes,
            functions,
            main_idx,
            code: main_idx,
            pc: 0,
            locals: Vec::new(),
            frames: Vec::new(),
            conts: Vec::new(),
            labels: 0,
            checker,
            static_ptrs,
            names: program.names,
            fn_names: program.fn_names,
            drops: program.drops,
            shared_cells: Vec::new(),
            scopes: HashMap::new(),
            input,
            output: Vec::new(),
            line: String::new(),
            steps: 0,
        }
    }

    fn loc(&self) -> Location {
        let name = self
            .fn_names
            .get(self.code)
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| {
                if self.code == self.main_idx {
                    "<main>".into()
                } else {
                    format!("<fn #{}>", self.code)
                }
            });
        Location { func_index: self.code, func_name: name, pc: self.pc }
    }

    fn fault<T>(&self, msg: impl Into<String>) -> MiriStep<T> {
        Err(MiriStop::Error(MiriError::RuntimeFault { message: msg.into(), loc: self.loc() }))
    }

    fn atom(&mut self, a: &Atom) -> MiriStep<MiriValue> {
        match a {
            Atom::Var(i) => self
                .locals
                .get(*i)
                .cloned()
                .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                    message: format!("local #{i} out of range"),
                    loc: self.loc(),
                })),
            Atom::Take(i) => match self.locals.get_mut(*i) {
                Some(slot) => Ok(std::mem::replace(slot, MiriValue::int(0))),
                None => self.fault(format!("local #{i} out of range")),
            },
            Atom::Int(n) => Ok(MiriValue::int(*n)),
        }
    }

    fn atoms(&mut self, xs: &[Atom]) -> MiriStep<Vec<MiriValue>> {
        let mut out = Vec::with_capacity(xs.len());
        for a in xs {
            out.push(self.atom(a)?);
        }
        Ok(out)
    }

    fn place(&self, pl: &Place) -> MiriStep<MiriValue> {
        let mut v = self.locals.get(pl.var).ok_or_else(|| {
            MiriStop::Error(MiriError::RuntimeFault {
                message: format!("local #{} out of range", pl.var),
                loc: self.loc(),
            })
        })?;
        for &i in &pl.path {
            match v {
                MiriValue::Data(d) => {
                    let len = d.fields.len();
                    v = d.fields.get(i).ok_or_else(|| {
                        MiriStop::Error(MiriError::OutOfBounds {
                            alloc_id: None,
                            access: AccessKind::Index,
                            addr: i as i128,
                            access_size: 1,
                            alloc_base: 0,
                            alloc_size: len,
                            loc: self.loc(),
                        })
                    })?;
                }
                _ => return self.fault("place projection on non-data value"),
            }
        }
        Ok(v.clone())
    }

    fn miri_int_op(
        &self,
        op: IntOp,
        w: i128,
        a: i128,
        pa: Option<Provenance>,
        b: i128,
        pb: Option<Provenance>,
    ) -> MiriStep<MiriValue> {
        let prov = match (op, pa, pb) {
            (IntOp::Add | IntOp::WAdd, Some(p), None) | (IntOp::Add | IntOp::WAdd, None, Some(p)) => Some(p),
            (IntOp::Add | IntOp::WAdd, Some(p1), Some(p2)) => {
                return Err(MiriStop::Error(MiriError::InvalidProvenance {
                    access: AccessKind::Offset,
                    addr: a,
                    expected_alloc: Some(p1.alloc_id),
                    target_alloc: Some(p2.alloc_id),
                    reason: format!(
                        "cannot add two pointers with provenance ({} and {})",
                        p1.alloc_id, p2.alloc_id
                    ),
                    loc: self.loc(),
                }));
            }
            (IntOp::Sub, Some(p), None) => Some(p),
            (IntOp::Sub, None, Some(p)) => {
                return Err(MiriStop::Error(MiriError::InvalidProvenance {
                    access: AccessKind::Offset,
                    addr: b,
                    expected_alloc: None,
                    target_alloc: Some(p.alloc_id),
                    reason: format!("cannot subtract pointer {} from plain integer", p.alloc_id),
                    loc: self.loc(),
                }));
            }
            (IntOp::Sub, Some(p1), Some(p2)) => {
                if p1.alloc_id != p2.alloc_id {
                    return Err(MiriStop::Error(MiriError::InvalidProvenance {
                        access: AccessKind::Offset,
                        addr: a,
                        expected_alloc: Some(p1.alloc_id),
                        target_alloc: Some(p2.alloc_id),
                        reason: format!(
                            "cannot subtract pointers from different allocations ({} and {})",
                            p1.alloc_id, p2.alloc_id
                        ),
                        loc: self.loc(),
                    }));
                }
                // Pointer difference within same allocation yields a plain offset.
                None
            }
            (IntOp::And | IntOp::Or | IntOp::Xor, Some(p), None)
            | (IntOp::And | IntOp::Or | IntOp::Xor, None, Some(p)) => Some(p),
            (IntOp::And | IntOp::Or | IntOp::Xor, Some(p1), Some(p2)) if p1.alloc_id != p2.alloc_id => {
                return Err(MiriStop::Error(MiriError::InvalidProvenance {
                    access: AccessKind::Offset,
                    addr: a,
                    expected_alloc: Some(p1.alloc_id),
                    target_alloc: Some(p2.alloc_id),
                    reason: format!(
                        "cannot combine pointers from different allocations ({} and {})",
                        p1.alloc_id, p2.alloc_id
                    ),
                    loc: self.loc(),
                }));
            }
            (IntOp::And | IntOp::Or | IntOp::Xor, Some(p), Some(_)) => Some(p),
            _ => None,
        };
        let res = int_op(op, w, a, b).ok_or_else(|| {
            MiriStop::Error(MiriError::RuntimeFault {
                message: format!("integer arithmetic overflow/fault in {op:?} (width {w})"),
                loc: self.loc(),
            })
        })?;
        Ok(MiriValue::Int { val: res, prov })
    }

    fn rhs(&mut self, r: &Rhs) -> MiriStep<MiriValue> {
        match r {
            Rhs::Atom(a) => self.atom(a),
            Rhs::Prim(p, args) => {
                let args = self.atoms(args)?;
                match p {
                    Prim::FixedGet => match args.as_slice() {
                        [MiriValue::Data(d), MiriValue::Int { val: i, .. }] => {
                            let len = d.fields.len();
                            let Ok(idx) = usize::try_from(*i) else {
                                return Err(MiriStop::Error(MiriError::OutOfBounds {
                                    alloc_id: None,
                                    access: AccessKind::Index,
                                    addr: *i,
                                    access_size: 1,
                                    alloc_base: 0,
                                    alloc_size: len,
                                    loc: self.loc(),
                                }));
                            };
                            d.fields.get(idx).cloned().ok_or_else(|| {
                                MiriStop::Error(MiriError::OutOfBounds {
                                    alloc_id: None,
                                    access: AccessKind::Index,
                                    addr: *i,
                                    access_size: 1,
                                    alloc_base: 0,
                                    alloc_size: len,
                                    loc: self.loc(),
                                })
                            })
                        }
                        _ => self.fault("invalid arguments to FixedGet"),
                    },
                    Prim::FixedSet => match args.as_slice() {
                        [MiriValue::Data(d), MiriValue::Int { val: i, .. }, v] => {
                            let len = d.fields.len();
                            let Ok(idx) = usize::try_from(*i) else {
                                return Err(MiriStop::Error(MiriError::OutOfBounds {
                                    alloc_id: None,
                                    access: AccessKind::Index,
                                    addr: *i,
                                    access_size: 1,
                                    alloc_base: 0,
                                    alloc_size: len,
                                    loc: self.loc(),
                                }));
                            };
                            if idx >= len {
                                return Err(MiriStop::Error(MiriError::OutOfBounds {
                                    alloc_id: None,
                                    access: AccessKind::Index,
                                    addr: *i,
                                    access_size: 1,
                                    alloc_base: 0,
                                    alloc_size: len,
                                    loc: self.loc(),
                                }));
                            }
                            let mut fields = d.fields.clone();
                            fields[idx] = v.clone();
                            Ok(MiriValue::data(d.tag, fields))
                        }
                        _ => self.fault("invalid arguments to FixedSet"),
                    },
                    Prim::FixedLen => match args.first() {
                        Some(MiriValue::Data(d)) => Ok(MiriValue::int(d.fields.len() as i128)),
                        _ => self.fault("invalid argument to FixedLen"),
                    },
                    Prim::FixedOf => match args.as_slice() {
                        [x, MiriValue::Int { val: n, .. }] if *n >= 0 => {
                            Ok(MiriValue::data(FIXED_BASE + *n as u64, vec![x.clone(); *n as usize]))
                        }
                        _ => self.fault("invalid arguments to FixedOf"),
                    },
                    Prim::Cast => args.into_iter().next().ok_or_else(|| {
                        MiriStop::Error(MiriError::RuntimeFault {
                            message: "Cast missing argument".into(),
                            loc: self.loc(),
                        })
                    }),
                    Prim::Conv(src, dst) => match args.as_slice() {
                        [MiriValue::Int { val: a, prov }] => {
                            let out = conv(*a, *src, *dst).ok_or_else(|| {
                                MiriStop::Error(MiriError::RuntimeFault {
                                    message: format!("integer conversion overflow ({src} -> {dst})"),
                                    loc: self.loc(),
                                })
                            })?;
                            let keep_prov = if dst.unsigned_abs() >= 64 || *dst == 0 { *prov } else { None };
                            Ok(MiriValue::Int { val: out, prov: keep_prov })
                        }
                        _ => self.fault("invalid arguments to Conv"),
                    },
                    Prim::FloatAs(kind, src, dst) => match args.as_slice() {
                        [MiriValue::Int { val: a, .. }] => {
                            Ok(MiriValue::int(float_as(*kind, *src, *dst, *a)))
                        }
                        _ => self.fault("invalid arguments to FloatAs"),
                    },
                    Prim::Int(op, w) => match args.as_slice() {
                        [MiriValue::Int { val: a, prov: pa }, MiriValue::Int { val: b, prov: pb }] => {
                            self.miri_int_op(*op, *w, *a, *pa, *b, *pb)
                        }
                        _ => self.fault("invalid arguments to integer primitive"),
                    },
                    _ => match args.as_slice() {
                        [MiriValue::Int { val: a, .. }, MiriValue::Int { val: b, .. }] => {
                            match prim(*p, &[Value::Int(*a), Value::Int(*b)]) {
                                Ok(Value::Int(res)) => Ok(MiriValue::int(res)),
                                _ => self.fault(format!("primitive {p:?} failed")),
                            }
                        }
                        _ => self.fault(format!("invalid arguments to primitive {p:?}")),
                    },
                }
            }
            Rhs::Construct(tag, args) => Ok(MiriValue::data(*tag, self.atoms(args)?)),
            Rhs::Place(pl) => self.place(pl),
            Rhs::Closure(func, caps) => {
                Ok(MiriValue::Clo(Rc::new(MiriClo { func: *func, caps: self.atoms(caps)? })))
            }
        }
    }

    fn call_fn(&mut self, func: usize, caps: &[MiriValue], mut args: Vec<MiriValue>) -> MiriStep<()> {
        if func >= self.functions {
            return self.fault(format!("function index {func} out of range"));
        }
        args.extend_from_slice(caps);
        self.code = func;
        self.pc = 0;
        self.locals = args;
        Ok(())
    }

    fn deliver(&mut self, mut v: MiriValue) -> MiriStep<()> {
        loop {
            match self.frames.pop() {
                None => return Err(MiriStop::Halt(v)),
                Some(MiriFrame::Ret { code, pc, mut locals }) => {
                    locals.push(v);
                    self.code = code;
                    self.pc = pc;
                    self.locals = locals;
                    return Ok(());
                }
                Some(MiriFrame::Handler { handler, .. }) => {
                    return self.call_fn(handler.ret, &handler.caps, vec![v]);
                }
                Some(MiriFrame::Label(_)) => {}
                Some(MiriFrame::Guard { func, caps }) => {
                    self.frames.push(MiriFrame::Yield(v));
                    return self.call_fn(func, &caps, Vec::new());
                }
                Some(MiriFrame::Cell(alloc_id)) => {
                    let loc = self.loc();
                    self.checker.release_cell(alloc_id, loc).map_err(MiriStop::Error)?;
                }
                Some(MiriFrame::Protector { alloc_id, tag, range }) => {
                    self.checker.unprotect_tag(alloc_id, tag, range);
                }
                Some(MiriFrame::Yield(w)) => v = w,
                Some(MiriFrame::Exit { target, after }) => return self.leave(target, after),
                Some(MiriFrame::Block { pc, keep }) => {
                    self.locals.truncate(keep);
                    self.locals.push(v);
                    self.pc = pc;
                    return Ok(());
                }
                Some(MiriFrame::Loop { id, handler, code, pc, keep }) => {
                    drop(v);
                    self.frames.push(MiriFrame::Loop { id, handler, code, pc, keep });
                    self.locals.truncate(keep);
                    self.code = code;
                    self.pc = pc;
                    return Ok(());
                }
            }
        }
    }

    fn leave(&mut self, target: Target, after: MiriAfter) -> MiriStep<()> {
        loop {
            let frame = self.frames.pop().ok_or_else(|| {
                MiriStop::Error(MiriError::RuntimeFault {
                    message: "exit target not found on stack".into(),
                    loc: self.loc(),
                })
            })?;
            if frame.is_target(target) {
                return match after {
                    MiriAfter::Yield(v) => self.deliver(v),
                    MiriAfter::Invoke { func, caps, args } => self.call_fn(func, &caps, args),
                };
            }
            match frame {
                MiriFrame::Guard { func, caps } => {
                    self.frames.push(MiriFrame::Exit { target, after });
                    return self.call_fn(func, &caps, Vec::new());
                }
                MiriFrame::Cell(alloc_id) => {
                    let loc = self.loc();
                    self.checker.release_cell(alloc_id, loc).map_err(MiriStop::Error)?;
                }
                MiriFrame::Protector { alloc_id, tag, range } => {
                    self.checker.unprotect_tag(alloc_id, tag, range);
                }
                _ => {}
            }
        }
    }

    fn apply(&mut self, callee: MiriValue, mut args: Vec<MiriValue>) -> MiriStep<()> {
        match callee {
            MiriValue::Clo(c) => self.call_fn(c.func, &c.caps, args),
            MiriValue::Cont(id) => {
                if args.len() != 1 {
                    return self.fault("continuation expects exactly 1 argument");
                }
                let segment = self
                    .conts
                    .get_mut(id)
                    .and_then(Option::take)
                    .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                        message: format!("continuation #{id} already consumed or invalid"),
                        loc: self.loc(),
                    }))?;
                self.frames.extend(segment);
                self.deliver(args.pop().unwrap())
            }
            MiriValue::Label(id) => {
                if args.len() != 1 {
                    return self.fault("label expects exactly 1 argument");
                }
                if !self.frames.iter().any(|f| f.is_target(Target::Label(id))) {
                    return self.fault(format!("label #{id} is no longer on the stack"));
                }
                self.leave(Target::Label(id), MiriAfter::Yield(args.pop().unwrap()))
            }
            _ => self.fault("attempted to call a non-callable value"),
        }
    }

    fn find_handler(&self, op: u64) -> MiriStep<(usize, u64, Rc<MiriHandler>, usize)> {
        for (at, frame) in self.frames.iter().enumerate().rev() {
            if let MiriFrame::Handler { id, handler } | MiriFrame::Loop { id, handler, .. } = frame {
                if let Some(&(_, arm)) = handler.ops.iter().find(|(o, _)| *o == op) {
                    return Ok((at, *id, Rc::clone(handler), arm));
                }
            }
        }
        self.fault(format!("unhandled effect operation {op}"))
    }

    fn lay_write(&mut self, ptr: MiriPointer, l: &Lay, v: MiriValue) -> MiriStep<()> {
        let loc = self.loc();
        match (l, v) {
            (Lay::Int(n, _), MiriValue::Int { val: x, prov }) => {
                let n = (*n).min(16);
                let align = n.clamp(1, 16);
                let bytes = (x as u128).to_le_bytes();
                self.checker
                    .write_bytes(ptr, &bytes[..n], align, prov, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
            }
            (Lay::Int(n, _), MiriValue::Ref { addr, prov, path, .. }) if steps(&path).is_empty() => {
                let n = (*n).min(16);
                let align = n.clamp(1, 16);
                let bytes = u128::from(addr).to_le_bytes();
                self.checker
                    .write_bytes(ptr, &bytes[..n], align, prov, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
            }
            (Lay::Fields(_, fs), MiriValue::Data(d)) => {
                if fs.len() != d.fields.len() {
                    return self.fault("field count mismatch in lay_write");
                }
                // Check overall struct alignment and liveness even for zero-field structs.
                let align = lay_align(l);
                self.checker
                    .check_byte_access(ptr, 0, align, AccessKind::Write, &loc)
                    .map_err(MiriStop::Error)?;
                for ((off, fl), fv) in fs.iter().zip(d.fields.iter()) {
                    let fptr = MiriPointer { addr: ptr.addr.wrapping_add(*off as u64), prov: ptr.prov };
                    self.lay_write(fptr, fl, fv.clone())?;
                }
            }
            (Lay::Tagged(cs), MiriValue::Data(d)) => {
                let i = cs
                    .iter()
                    .position(|(t, _)| *t == d.tag)
                    .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                        message: format!("unknown constructor tag {} for tagged layout", d.tag),
                        loc: loc.clone(),
                    }))?;
                let align = lay_align(l);
                self.checker
                    .check_byte_access(ptr, 1, align, AccessKind::Write, &loc)
                    .map_err(MiriStop::Error)?;
                self.checker
                    .write_bytes(ptr, &[i as u8], 1, None, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
                let fs = &cs[i].1;
                if fs.len() != d.fields.len() {
                    return self.fault("variant field count mismatch in lay_write");
                }
                for ((off, fl), fv) in fs.iter().zip(d.fields.iter()) {
                    let fptr = MiriPointer { addr: ptr.addr.wrapping_add(*off as u64), prov: ptr.prov };
                    self.lay_write(fptr, fl, fv.clone())?;
                }
            }
            (Lay::Addr, MiriValue::Ref { addr, prov, path, .. }) if steps(&path).is_empty() => {
                self.checker
                    .write_bytes(ptr, &addr.to_le_bytes(), 8, prov, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
            }
            (Lay::Addr, MiriValue::Int { val, prov }) => {
                self.checker
                    .write_bytes(ptr, &(val as u64).to_le_bytes(), 8, prov, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
            }
            (Lay::Addr, v) => {
                let id = self.checker.hold_value(v);
                self.checker
                    .write_bytes(ptr, &(HELD_REF | id).to_le_bytes(), 8, None, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
            }
            (l, v) if l.is_held() => {
                let id = self.checker.hold_value(v);
                self.checker
                    .write_bytes(ptr, &id.to_le_bytes(), 8, None, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
            }
            (Lay::Nothing, _) => {
                self.checker
                    .check_byte_access(ptr, 0, 1, AccessKind::Write, &loc)
                    .map_err(MiriStop::Error)?;
            }
            _ => return self.fault("value does not match layout in lay_write"),
        }
        Ok(())
    }

    fn lay_read(&mut self, ptr: MiriPointer, l: &Lay) -> MiriStep<MiriValue> {
        let loc = self.loc();
        match l {
            Lay::Int(n, signed) => {
                let n = (*n).min(16);
                let align = n.clamp(1, 16);
                let (bytes, prov) = self
                    .checker
                    .read_bytes(ptr, n, align, AccessKind::Read, loc)
                    .map_err(MiriStop::Error)?;
                let mut raw = [0u8; 16];
                raw[..n].copy_from_slice(&bytes);
                let width = (8 * n) as i128;
                let val = sized(u128::from_le_bytes(raw), if *signed { width } else { -width });
                Ok(MiriValue::Int { val, prov })
            }
            Lay::Fields(tag, fs) => {
                let align = lay_align(l);
                self.checker
                    .check_byte_access(ptr, 0, align, AccessKind::Read, &loc)
                    .map_err(MiriStop::Error)?;
                let mut out = Vec::with_capacity(fs.len());
                for (off, fl) in fs {
                    let fptr = MiriPointer { addr: ptr.addr.wrapping_add(*off as u64), prov: ptr.prov };
                    out.push(self.lay_read(fptr, fl)?);
                }
                Ok(MiriValue::data(*tag, out))
            }
            Lay::Tagged(cs) => {
                let align = lay_align(l);
                self.checker
                    .check_byte_access(ptr, 1, align, AccessKind::Read, &loc)
                    .map_err(MiriStop::Error)?;
                let (tag_bytes, _) = self
                    .checker
                    .read_bytes(ptr, 1, 1, AccessKind::Read, loc.clone())
                    .map_err(MiriStop::Error)?;
                let (tag, fs) = cs.get(tag_bytes[0] as usize).ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault {
                        message: format!("invalid discriminant {} in tagged layout", tag_bytes[0]),
                        loc,
                    })
                })?;
                let mut out = Vec::with_capacity(fs.len());
                for (off, fl) in fs {
                    let fptr = MiriPointer { addr: ptr.addr.wrapping_add(*off as u64), prov: ptr.prov };
                    out.push(self.lay_read(fptr, fl)?);
                }
                Ok(MiriValue::data(*tag, out))
            }
            Lay::Addr => {
                let (bytes, prov) = self
                    .checker
                    .read_bytes(ptr, 8, 8, AccessKind::Read, loc.clone())
                    .map_err(MiriStop::Error)?;
                let a = u64::from_le_bytes(bytes.try_into().unwrap());
                if a & HELD_REF != 0 {
                    Ok(self.checker.get_held(a & !HELD_REF, &loc).map_err(MiriStop::Error)?.clone())
                } else {
                    Ok(MiriValue::Ref { addr: a, prov, path: None, ref_size: None })
                }
            }
            Lay::Held | Lay::Boxed(_) | Lay::Callable => {
                let (bytes, _) = self
                    .checker
                    .read_bytes(ptr, 8, 8, AccessKind::Read, loc.clone())
                    .map_err(MiriStop::Error)?;
                let id = u64::from_le_bytes(bytes.try_into().unwrap());
                Ok(self.checker.get_held(id, &loc).map_err(MiriStop::Error)?.clone())
            }
            Lay::Nothing => self.fault("attempted to read Lay::Nothing"),
        }
    }

    fn lay_path<'a, 'p>(
        &mut self,
        mut ptr: MiriPointer,
        mut l: &'a Lay,
        path: &'p [MiriValue],
    ) -> MiriStep<(MiriPointer, &'a Lay, &'p [MiriValue])> {
        let loc = self.loc();
        for (k, step) in path.iter().enumerate() {
            if l.is_held() {
                return Ok((ptr, l, &path[k..]));
            }
            let MiriValue::Int { val: i, .. } = step else {
                return self.fault("non-integer path step in TagL");
            };
            let fs = match l {
                Lay::Fields(_, fs) => fs,
                Lay::Tagged(cs) => {
                    let (tag_bytes, _) = self
                        .checker
                        .read_bytes(ptr, 1, 1, AccessKind::Read, loc.clone())
                        .map_err(MiriStop::Error)?;
                    &cs.get(tag_bytes[0] as usize)
                        .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                            message: "invalid discriminant in TagL".into(),
                            loc: loc.clone(),
                        }))?
                        .1
                }
                _ => return self.fault("TagL path into scalar layout"),
            };
            let idx = usize::try_from(*i).map_err(|_| {
                MiriStop::Error(MiriError::OutOfBounds {
                    alloc_id: ptr.prov.map(|p| p.alloc_id),
                    access: AccessKind::Index,
                    addr: *i,
                    access_size: 1,
                    alloc_base: 0,
                    alloc_size: fs.len(),
                    loc: loc.clone(),
                })
            })?;
            let (off, fl) = fs.get(idx).ok_or_else(|| {
                MiriStop::Error(MiriError::OutOfBounds {
                    alloc_id: ptr.prov.map(|p| p.alloc_id),
                    access: AccessKind::Index,
                    addr: *i,
                    access_size: 1,
                    alloc_base: 0,
                    alloc_size: fs.len(),
                    loc: loc.clone(),
                })
            })?;
            ptr.addr = ptr.addr.wrapping_add(*off as u64);
            l = fl;
        }
        Ok((ptr, l, &[]))
    }

    fn miri_atomic(&mut self, k: u64, l: &Lay, args: &[MiriValue]) -> MiriStep<MiriValue> {
        let loc = self.loc();
        match (k, args) {
            (4, [_]) => return Ok(MiriValue::unit()),
            (5, [p, expected, timeout]) => {
                let (addr_i, prov) = p.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "futex_wait bad pointer".into(), loc: loc.clone() })
                })?;
                let (exp, _) = expected.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "futex_wait bad expected".into(), loc: loc.clone() })
                })?;
                let (to, _) = timeout.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "futex_wait bad timeout".into(), loc: loc.clone() })
                })?;
                let addr = u64::try_from(addr_i).map_err(|_| {
                    MiriStop::Error(MiriError::InvalidProvenance {
                        access: AccessKind::Atomic,
                        addr: addr_i,
                        expected_alloc: prov.map(|p| p.alloc_id),
                        target_alloc: None,
                        reason: "negative address in futex_wait".into(),
                        loc: loc.clone(),
                    })
                })?;
                let (bytes, _) = self
                    .checker
                    .read_bytes(MiriPointer { addr, prov }, 4, 4, AccessKind::Atomic, loc.clone())
                    .map_err(MiriStop::Error)?;
                let cur = u32::from_le_bytes(bytes.try_into().unwrap());
                if cur != exp as u32 {
                    return Ok(MiriValue::int(1));
                }
                if to >= 0 {
                    return Ok(MiriValue::int(2));
                }
                return self.fault("single-threaded futex_wait deadlock under Miri");
            }
            (6, [p, _n]) => {
                let (addr_i, prov) = p.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "futex_wake bad pointer".into(), loc: loc.clone() })
                })?;
                let addr = u64::try_from(addr_i).map_err(|_| {
                    MiriStop::Error(MiriError::InvalidProvenance {
                        access: AccessKind::Atomic,
                        addr: addr_i,
                        expected_alloc: prov.map(|p| p.alloc_id),
                        target_alloc: None,
                        reason: "negative address in futex_wake".into(),
                        loc: loc.clone(),
                    })
                })?;
                self.checker
                    .check_byte_access(MiriPointer { addr, prov }, 4, 4, AccessKind::Atomic, &loc)
                    .map_err(MiriStop::Error)?;
                return Ok(MiriValue::int(0));
            }
            _ => {}
        }

        let (bytes, signed, tag) = match l {
            Lay::Int(n, s) => (*n, *s, None),
            Lay::Fields(tag, fs) if fs.len() == 1 => (8, false, Some(*tag)),
            _ => return self.fault("unsupported layout in AtomicL"),
        };
        if !matches!(bytes, 1 | 2 | 4 | 8) {
            return self.fault(format!("unsupported atomic width {bytes}"));
        }

        let (p, op, x, x_prov, y, y_prov) = match (k, args) {
            (0, [p, _o]) => (p, 0i128, 0u64, None, 0u64, None),
            (1, [p, v, _o]) => {
                let (xv, xp) = v.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "atomic store bad value".into(), loc: loc.clone() })
                })?;
                (p, 0, xv as u64, xp, 0, None)
            }
            (2, [op, p, v, _o]) => {
                let (opv, _) = op.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "atomic rmw bad op".into(), loc: loc.clone() })
                })?;
                let (xv, xp) = v.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "atomic rmw bad value".into(), loc: loc.clone() })
                })?;
                (p, opv, xv as u64, xp, 0, None)
            }
            (3, [p, e, n, _ok, _fail]) => {
                let (ev, _) = e.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "atomic cas bad expected".into(), loc: loc.clone() })
                })?;
                let (nv, np) = n.as_ptr_int().ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "atomic cas bad new".into(), loc: loc.clone() })
                })?;
                (p, 0, ev as u64, None, nv as u64, np)
            }
            _ => return self.fault("invalid arguments to AtomicL"),
        };

        let (addr_i, prov) = p.as_ptr_int().ok_or_else(|| {
            MiriStop::Error(MiriError::RuntimeFault { message: "atomic bad pointer".into(), loc: loc.clone() })
        })?;
        let addr = u64::try_from(addr_i).map_err(|_| {
            MiriStop::Error(MiriError::InvalidProvenance {
                access: AccessKind::Atomic,
                addr: addr_i,
                expected_alloc: prov.map(|p| p.alloc_id),
                target_alloc: None,
                reason: "negative address in AtomicL".into(),
                loc: loc.clone(),
            })
        })?;
        let ptr = MiriPointer { addr, prov };
        let mask = if bytes == 8 { u64::MAX } else { (1u64 << (bytes * 8)) - 1 };

        if k == 1 {
            let raw = (x & mask).to_le_bytes();
            self.checker
                .write_bytes(ptr, &raw[..bytes], bytes, x_prov, AccessKind::Atomic, loc)
                .map_err(MiriStop::Error)?;
            return Ok(MiriValue::unit());
        }

        let (old_bytes, old_prov) = self
            .checker
            .read_bytes(ptr, bytes, bytes, AccessKind::Atomic, loc.clone())
            .map_err(MiriStop::Error)?;
        let mut raw8 = [0u8; 8];
        raw8[..bytes].copy_from_slice(&old_bytes);
        let old = u64::from_le_bytes(raw8) & mask;

        let new_opt: Option<(u64, Option<Provenance>)> = match k {
            0 => None,
            2 => {
                let s_old = sized(u128::from(old), (8 * bytes) as i128);
                let s_x = sized(u128::from(x & mask), (8 * bytes) as i128);
                let next = match op {
                    0 => (x & mask, x_prov),
                    1 => (old.wrapping_add(x) & mask, old_prov.or(x_prov)),
                    2 => (old.wrapping_sub(x) & mask, old_prov),
                    3 => (old & x & mask, old_prov),
                    4 => ((old | x) & mask, old_prov),
                    5 => ((old ^ x) & mask, old_prov),
                    6 => (s_old.max(s_x) as u64 & mask, None),
                    7 => (s_old.min(s_x) as u64 & mask, None),
                    8 => (old.max(x & mask), None),
                    9 => (old.min(x & mask), None),
                    _ => return self.fault(format!("unknown atomic rmw op {op}")),
                };
                Some(next)
            }
            3 => {
                if old == (x & mask) {
                    Some((y & mask, y_prov))
                } else {
                    None
                }
            }
            _ => return self.fault(format!("unknown atomic kind {k}")),
        };

        if let Some((nv, np)) = new_opt {
            let wbytes = nv.to_le_bytes();
            self.checker
                .write_bytes(ptr, &wbytes[..bytes], bytes, np, AccessKind::Atomic, loc)
                .map_err(MiriStop::Error)?;
        }

        Ok(match tag {
            Some(tag) => MiriValue::data(tag, vec![MiriValue::Int { val: i128::from(old), prov: old_prov }]),
            None => MiriValue::Int {
                val: sized(u128::from(old), if signed { 8 * bytes as i128 } else { -(8 * bytes as i128) }),
                prov: if bytes == 8 { old_prov } else { None },
            },
        })
    }

    fn ptr_from_int(&self, val: i128, prov: Option<Provenance>, access: AccessKind) -> MiriStep<MiriPointer> {
        let addr = u64::try_from(val).map_err(|_| {
            MiriStop::Error(MiriError::InvalidProvenance {
                access,
                addr: val,
                expected_alloc: prov.map(|p| p.alloc_id),
                target_alloc: None,
                reason: "address is negative or exceeds 64-bit address space".into(),
                loc: self.loc(),
            })
        })?;
        Ok(MiriPointer { addr, prov })
    }

    fn mem(&mut self, op: MemOp, mut args: Vec<MiriValue>) -> MiriStep<MiriValue> {
        let loc = self.loc();
        let op = match (op, args.as_slice()) {
            (MemOp::SizeOf | MemOp::AlignOf, [_]) => return Ok(MiriValue::int(8)),
            (MemOp::Deref, [base, MiriValue::Int { val: at, prov }, _]) => {
                let ptr = self.ptr_from_int(*at, *prov, AccessKind::Deref)?;
                let base_prov = match base {
                    MiriValue::Data(d) => match d.fields.as_slice() {
                        [MiriValue::Int { prov: bp, .. }] => *bp,
                        _ => None,
                    },
                    MiriValue::Int { prov: bp, .. } => *bp,
                    MiriValue::Ref { prov: bp, .. } => *bp,
                    _ => None,
                };
                let checked = self
                    .checker
                    .check_deref(ptr, base_prov, loc)
                    .map_err(MiriStop::Error)?;
                return Ok(MiriValue::Ref { addr: checked.addr, prov: checked.prov, path: None, ref_size: None });
            }
            (
                op @ (MemOp::Load | MemOp::Store | MemOp::Swap | MemOp::Tag | MemOp::Focus),
                [MiriValue::Ref { addr, prov, .. }, ..],
            ) if !self.checker.is_value_cell(MiriPointer { addr: *addr, prov: *prov }) => {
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
        if let (
            MemOp::LoadL(_) | MemOp::StoreL(_) | MemOp::SwapL(_) | MemOp::TagL(_) | MemOp::FocusL(_),
            Some(MiriValue::Int { val: a, prov }),
        ) = (&op, args.first())
        {
            let access = if storing { AccessKind::Write } else { AccessKind::Read };
            let ptr = self.ptr_from_int(*a, *prov, access)?;
            args[0] = MiriValue::Ref { addr: ptr.addr, prov: ptr.prov, path: None, ref_size: None };
        }

        match (op, args.as_mut_slice()) {
            (MemOp::AtomicL(k, l), args) => self.miri_atomic(k, &l, args),
            (MemOp::AddressOf, [MiriValue::Ref { addr, prov, path, .. }, MiriValue::Int { val: tag, .. }])
                if steps(path).is_empty() =>
            {
                let tag = u64::try_from(*tag).map_err(|_| {
                    MiriStop::Error(MiriError::RuntimeFault { message: "invalid tag in AddressOf".into(), loc: loc.clone() })
                })?;
                let raw_ptr = if prov.is_some() && self.checker.config().tree_borrows {
                    self.checker
                        .retag_raw(MiriPointer { addr: *addr, prov: *prov }, loc)
                        .map_err(MiriStop::Error)?
                } else {
                    MiriPointer { addr: *addr, prov: *prov }
                };
                Ok(MiriValue::data(tag, vec![MiriValue::Int { val: i128::from(raw_ptr.addr), prov: raw_ptr.prov }]))
            }
            (MemOp::StaticAt, [MiriValue::Int { val: i, .. }]) => {
                let idx = usize::try_from(*i).map_err(|_| {
                    MiriStop::Error(MiriError::OutOfBounds {
                        alloc_id: None,
                        access: AccessKind::Index,
                        addr: *i,
                        access_size: 1,
                        alloc_base: 0,
                        alloc_size: self.static_ptrs.len(),
                        loc: loc.clone(),
                    })
                })?;
                let ptr = self.static_ptrs.get(idx).copied().ok_or_else(|| {
                    MiriStop::Error(MiriError::OutOfBounds {
                        alloc_id: None,
                        access: AccessKind::Index,
                        addr: *i,
                        access_size: 1,
                        alloc_base: 0,
                        alloc_size: self.static_ptrs.len(),
                        loc,
                    })
                })?;
                Ok(MiriValue::ptr(ptr))
            }
            // Held value ref with non-empty path
            (MemOp::LoadL(_), [MiriValue::Ref { addr, prov, path, .. }]) if !steps(path).is_empty() => {
                let (bytes, _) = self
                    .checker
                    .read_bytes(MiriPointer { addr: *addr, prov: *prov }, 8, 8, AccessKind::Read, loc.clone())
                    .map_err(MiriStop::Error)?;
                let id = u64::from_le_bytes(bytes.try_into().unwrap());
                let v = self.checker.get_held(id, &loc).map_err(MiriStop::Error)?;
                Ok(miri_part(v, steps(path), &loc).map_err(MiriStop::Error)?.clone())
            }
            (MemOp::StoreL(_) | MemOp::SwapL(_), [MiriValue::Ref { addr, prov, path, .. }, _])
                if !steps(path).is_empty() =>
            {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let p = path.clone();
                let new = args.pop().unwrap();
                let id = self
                    .checker
                    .read_held_for_write(ptr, loc.clone())
                    .map_err(MiriStop::Error)?;
                let v = self.checker.get_held_mut(id, &loc).map_err(MiriStop::Error)?;
                let old = std::mem::replace(miri_part_mut(v, steps(&p), &loc).map_err(MiriStop::Error)?, new);
                Ok(if storing { MiriValue::unit() } else { old })
            }
            (MemOp::TagL(_), [MiriValue::Ref { addr, prov, path, .. }, rest @ ..]) if !steps(path).is_empty() => {
                let (bytes, _) = self
                    .checker
                    .read_bytes(MiriPointer { addr: *addr, prov: *prov }, 8, 8, AccessKind::Read, loc.clone())
                    .map_err(MiriStop::Error)?;
                let id = u64::from_le_bytes(bytes.try_into().unwrap());
                let v = self.checker.get_held(id, &loc).map_err(MiriStop::Error)?;
                let sub = miri_part(v, steps(path), &loc).map_err(MiriStop::Error)?;
                Ok(miri_tag_at(sub, rest))
            }
            (MemOp::FocusL(l), [MiriValue::Ref { addr, prov, path, ref_size }, rest @ ..])
                if !steps(path).is_empty() || l.is_held() =>
            {
                let step = match rest {
                    [MiriValue::Int { val: i, .. }] if *i >= 0 => (0, usize::try_from(*i).unwrap_or(usize::MAX)),
                    [MiriValue::Int { val: i, .. }, MiriValue::Int { val: built, .. }]
                        if *i >= 0 && *built >= -1 =>
                    {
                        ((*built + 1) as u64, usize::try_from(*i).unwrap_or(usize::MAX))
                    }
                    _ => return self.fault("invalid FocusL arguments"),
                };
                let mut new_path = steps(path).to_vec();
                new_path.push(step);
                Ok(MiriValue::Ref { addr: *addr, prov: *prov, path: Some(new_path.into()), ref_size: *ref_size })
            }
            (MemOp::LoadL(l), [MiriValue::Ref { addr, prov, .. }]) => {
                self.lay_read(MiriPointer { addr: *addr, prov: *prov }, &l)
            }
            (MemOp::StoreL(l), [MiriValue::Ref { addr, prov, .. }, v]) => {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let v = v.clone();
                self.lay_write(ptr, &l, v)?;
                Ok(MiriValue::unit())
            }
            (MemOp::SwapL(l), [MiriValue::Ref { addr, prov, .. }, v]) => {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let v = v.clone();
                let old = self.lay_read(ptr, &l)?;
                self.lay_write(ptr, &l, v)?;
                Ok(old)
            }
            (MemOp::TagL(l), [MiriValue::Ref { addr, prov, .. }, path @ ..]) => {
                let (at, l2, rest) = self.lay_path(MiriPointer { addr: *addr, prov: *prov }, &l, path)?;
                if l2.is_held() {
                    let (bytes, _) = self
                        .checker
                        .read_bytes(at, 8, 8, AccessKind::Read, loc.clone())
                        .map_err(MiriStop::Error)?;
                    let id = u64::from_le_bytes(bytes.try_into().unwrap());
                    let v = self.checker.get_held(id, &loc).map_err(MiriStop::Error)?;
                    return Ok(miri_tag_at(v, rest));
                }
                Ok(MiriValue::int(match l2 {
                    Lay::Fields(tag, _) => *tag as i128,
                    Lay::Tagged(cs) => {
                        let (bytes, _) = self
                            .checker
                            .read_bytes(at, 1, 1, AccessKind::Read, loc)
                            .map_err(MiriStop::Error)?;
                        cs.get(bytes[0] as usize).map(|c| c.0 as i128).unwrap_or(-1)
                    }
                    _ => -1,
                }))
            }
            (MemOp::FocusL(l), [MiriValue::Ref { addr, prov, .. }, MiriValue::Int { val: i, .. }, MiriValue::Int { val: -1, .. }])
            | (MemOp::FocusL(l), [MiriValue::Ref { addr, prov, .. }, MiriValue::Int { val: i, .. }]) => match &*l {
                Lay::Fields(_, fs) => {
                    let idx = usize::try_from(*i).map_err(|_| {
                        MiriStop::Error(MiriError::OutOfBounds {
                            alloc_id: prov.map(|p| p.alloc_id),
                            access: AccessKind::Index,
                            addr: *i,
                            access_size: 1,
                            alloc_base: 0,
                            alloc_size: fs.len(),
                            loc: loc.clone(),
                        })
                    })?;
                    let (off, fl) = fs.get(idx).ok_or_else(|| {
                        MiriStop::Error(MiriError::OutOfBounds {
                            alloc_id: prov.map(|p| p.alloc_id),
                            access: AccessKind::Index,
                            addr: *i,
                            access_size: 1,
                            alloc_base: 0,
                            alloc_size: fs.len(),
                            loc: loc.clone(),
                        })
                    })?;
                    let focused = self
                        .checker
                        .ptr_offset(MiriPointer { addr: *addr, prov: *prov }, *off as i128, loc)
                        .map_err(MiriStop::Error)?;
                    Ok(MiriValue::Ref {
                        addr: focused.addr,
                        prov: focused.prov,
                        path: None,
                        ref_size: lay_size(fl),
                    })
                }
                _ => self.fault("FocusL on non-Fields layout"),
            },
            (
                MemOp::FocusL(l),
                [MiriValue::Ref { addr, prov, .. }, MiriValue::Int { val: i, .. }, MiriValue::Int { val: built, .. }],
            ) => match &*l {
                Lay::Tagged(cs) => {
                    let fs = &cs
                        .iter()
                        .find(|c| c.0 as i128 == *built)
                        .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                            message: format!("unknown variant tag {built} in FocusL"),
                            loc: loc.clone(),
                        }))?
                        .1;
                    let idx = usize::try_from(*i).map_err(|_| {
                        MiriStop::Error(MiriError::OutOfBounds {
                            alloc_id: prov.map(|p| p.alloc_id),
                            access: AccessKind::Index,
                            addr: *i,
                            access_size: 1,
                            alloc_base: 0,
                            alloc_size: fs.len(),
                            loc: loc.clone(),
                        })
                    })?;
                    let (off, fl) = fs.get(idx).ok_or_else(|| {
                        MiriStop::Error(MiriError::OutOfBounds {
                            alloc_id: prov.map(|p| p.alloc_id),
                            access: AccessKind::Index,
                            addr: *i,
                            access_size: 1,
                            alloc_base: 0,
                            alloc_size: fs.len(),
                            loc: loc.clone(),
                        })
                    })?;
                    let focused = self
                        .checker
                        .ptr_offset(MiriPointer { addr: *addr, prov: *prov }, *off as i128, loc)
                        .map_err(MiriStop::Error)?;
                    Ok(MiriValue::Ref {
                        addr: focused.addr,
                        prov: focused.prov,
                        path: None,
                        ref_size: lay_size(fl),
                    })
                }
                _ => self.fault("FocusL with variant tag on non-Tagged layout"),
            },
            // Heap memory operations
            (MemOp::Alloc, [MiriValue::Int { val: size, .. }, MiriValue::Int { val: align, .. }]) => {
                let ptr = self
                    .checker
                    .alloc_heap_raw(*size, *align, true, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::ptr(ptr))
            }
            (MemOp::AllocUnset, [MiriValue::Int { val: size, .. }, MiriValue::Int { val: align, .. }]) => {
                let ptr = self
                    .checker
                    .alloc_heap_raw(*size, *align, false, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::ptr(ptr))
            }
            (MemOp::Free, [MiriValue::Int { val: at, prov }]) => {
                let ptr = self.ptr_from_int(*at, *prov, AccessKind::Free)?;
                self.checker.free_heap(ptr, loc).map_err(MiriStop::Error)?;
                Ok(MiriValue::unit())
            }
            (
                MemOp::Realloc,
                [MiriValue::Int { val: at, prov }, MiriValue::Int { val: size, .. }, MiriValue::Int { val: align, .. }],
            ) => {
                let ptr = self.ptr_from_int(*at, *prov, AccessKind::Realloc)?;
                let new_ptr = self
                    .checker
                    .realloc_heap(ptr, *size, *align, true, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::ptr(new_ptr))
            }
            (
                MemOp::ReallocUnset,
                [MiriValue::Int { val: at, prov }, MiriValue::Int { val: size, .. }, MiriValue::Int { val: align, .. }],
            ) => {
                let ptr = self.ptr_from_int(*at, *prov, AccessKind::Realloc)?;
                let new_ptr = self
                    .checker
                    .realloc_heap(ptr, *size, *align, false, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::ptr(new_ptr))
            }
            (MemOp::ReadBits, [MiriValue::Int { val: at, prov }, MiriValue::Int { val: width, .. }]) => {
                let ptr = self.ptr_from_int(*at, *prov, AccessKind::Read)?;
                let n = (width.unsigned_abs() as usize / 8).min(16);
                let align = n.clamp(1, 16);
                let (bytes, rprov) = self
                    .checker
                    .read_bytes(ptr, n, align, AccessKind::Read, loc)
                    .map_err(MiriStop::Error)?;
                let mut raw = [0u8; 16];
                raw[..n].copy_from_slice(&bytes);
                let val = sized(u128::from_le_bytes(raw), *width);
                Ok(MiriValue::Int { val, prov: rprov })
            }
            (
                MemOp::WriteBits,
                [MiriValue::Int { val: at, prov }, MiriValue::Int { val: width, .. }, MiriValue::Int { val: v, prov: vprov }],
            ) => {
                let ptr = self.ptr_from_int(*at, *prov, AccessKind::Write)?;
                let n = (width.unsigned_abs() as usize / 8).min(16);
                let align = n.clamp(1, 16);
                let raw = (*v as u128).to_le_bytes();
                self.checker
                    .write_bytes(ptr, &raw[..n], align, *vprov, AccessKind::Write, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::unit())
            }
            (MemOp::Offset, [MiriValue::Data(d), MiriValue::Int { val: n, .. }]) => match d.fields.as_slice() {
                [MiriValue::Int { val: a, prov }] => {
                    let ptr = self.ptr_from_int(*a, *prov, AccessKind::Offset)?;
                    let next = self.checker.ptr_offset(ptr, *n, loc).map_err(MiriStop::Error)?;
                    Ok(MiriValue::data(d.tag, vec![MiriValue::ptr(next)]))
                }
                _ => self.fault("invalid pointer payload in MemOp::Offset"),
            },
            (
                MemOp::Differ,
                [MiriValue::Int { val: a, prov: pa }, MiriValue::Int { val: b, prov: pb }, MiriValue::Int { val: n, .. }],
            ) => {
                let len = usize::try_from(*n).map_err(|_| {
                    MiriStop::Error(MiriError::InvalidLayout {
                        size: *n,
                        align: 1,
                        reason: "negative length in MemOp::Differ".into(),
                        loc: loc.clone(),
                    })
                })?;
                let ptr_a = self.ptr_from_int(*a, *pa, AccessKind::Compare)?;
                let ptr_b = self.ptr_from_int(*b, *pb, AccessKind::Compare)?;
                let same = self
                    .checker
                    .compare_bytes(ptr_a, ptr_b, len, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::int(i128::from(!same)))
            }
            (
                MemOp::Copy,
                [MiriValue::Int { val: to, prov: pto }, MiriValue::Int { val: from, prov: pfrom }, MiriValue::Int { val: n, .. }],
            ) => {
                let len = usize::try_from(*n).map_err(|_| {
                    MiriStop::Error(MiriError::InvalidLayout {
                        size: *n,
                        align: 1,
                        reason: "negative length in MemOp::Copy".into(),
                        loc: loc.clone(),
                    })
                })?;
                let dst = self.ptr_from_int(*to, *pto, AccessKind::CopyDst)?;
                let src = self.ptr_from_int(*from, *pfrom, AccessKind::CopySrc)?;
                self.checker
                    .copy_bytes(dst, src, len, loc)
                    .map_err(MiriStop::Error)?;
                Ok(MiriValue::unit())
            }
            // Value cell operations
            (MemOp::Load, [MiriValue::Ref { addr, prov, path, .. }]) => {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let whole = self.checker.read_value_cell(ptr, &loc).map_err(MiriStop::Error)?;
                Ok(miri_part(whole, steps(path), &loc).map_err(MiriStop::Error)?.clone())
            }
            (MemOp::Store, [MiriValue::Ref { addr, prov, path, .. }, _]) => {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let p = path.clone();
                let new = args.pop().unwrap();
                if steps(&p).is_empty() {
                    self.checker.write_value_cell(ptr, new, &loc).map_err(MiriStop::Error)?;
                } else {
                    let whole = self
                        .checker
                        .value_cell_mut(ptr, AccessKind::Write, &loc)
                        .map_err(MiriStop::Error)?;
                    *miri_part_mut(whole, steps(&p), &loc).map_err(MiriStop::Error)? = new;
                }
                Ok(MiriValue::unit())
            }
            (MemOp::Swap, [MiriValue::Ref { addr, prov, path, .. }, _]) => {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let p = path.clone();
                let new = args.pop().unwrap();
                let whole = self
                    .checker
                    .value_cell_mut(ptr, AccessKind::Write, &loc)
                    .map_err(MiriStop::Error)?;
                let old = std::mem::replace(miri_part_mut(whole, steps(&p), &loc).map_err(MiriStop::Error)?, new);
                Ok(old)
            }
            (MemOp::Focus, [MiriValue::Ref { addr, prov, path, ref_size }, MiriValue::Int { val: i, .. }]) => {
                if *i < 0 {
                    return Err(MiriStop::Error(MiriError::OutOfBounds {
                        alloc_id: prov.map(|p| p.alloc_id),
                        access: AccessKind::Index,
                        addr: *i,
                        access_size: 1,
                        alloc_base: 0,
                        alloc_size: 0,
                        loc,
                    }));
                }
                let mut new_path = steps(path).to_vec();
                new_path.push((0, usize::try_from(*i).unwrap_or(usize::MAX)));
                Ok(MiriValue::Ref { addr: *addr, prov: *prov, path: Some(new_path.into()), ref_size: *ref_size })
            }
            (
                MemOp::Focus,
                [MiriValue::Ref { addr, prov, path, ref_size }, MiriValue::Int { val: i, .. }, MiriValue::Int { val: built, .. }],
            ) => {
                if *i < 0 || *built < -1 {
                    return self.fault("invalid Focus arguments");
                }
                let mut new_path = steps(path).to_vec();
                new_path.push(((*built + 1) as u64, usize::try_from(*i).unwrap_or(usize::MAX)));
                Ok(MiriValue::Ref { addr: *addr, prov: *prov, path: Some(new_path.into()), ref_size: *ref_size })
            }
            (MemOp::Tag, [MiriValue::Ref { addr, prov, path, .. }, ..]) => {
                let ptr = MiriPointer { addr: *addr, prov: *prov };
                let p = path.clone();
                let rest: Vec<MiriValue> = args.drain(1..).collect();
                let whole = self.checker.read_value_cell(ptr, &loc).map_err(MiriStop::Error)?;
                let sub = miri_part(whole, steps(&p), &loc).map_err(MiriStop::Error)?;
                Ok(miri_tag_at(sub, &rest))
            }
            _ => self.fault("invalid arguments to memory operation"),
        }
    }

    fn push_ret(&mut self) {
        let locals = std::mem::take(&mut self.locals);
        self.frames.push(MiriFrame::Ret { code: self.code, pc: self.pc + 1, locals });
    }

    fn call_nested(&mut self, callee: MiriValue, args: Vec<MiriValue>) -> MiriStep<MiriValue> {
        let saved_code = self.code;
        let saved_pc = self.pc;
        let saved_locals = std::mem::take(&mut self.locals);
        let saved_frames = std::mem::take(&mut self.frames);
        self.apply(callee, args)?;
        let res = loop {
            match self.step() {
                Ok(()) => {}
                Err(MiriStop::Halt(v)) => break Ok(v),
                Err(MiriStop::Error(e)) => break Err(MiriStop::Error(e)),
            }
        };
        self.code = saved_code;
        self.pc = saved_pc;
        self.locals = saved_locals;
        self.frames = saved_frames;
        res
    }

    fn step(&mut self) -> MiriStep<()> {
        self.steps += 1;
        let instr = self
            .codes
            .get(self.code)
            .and_then(|c| c.get(self.pc))
            .cloned()
            .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                message: "program counter out of bounds".into(),
                loc: self.loc(),
            }))?;

        match instr {
            Instr::Op(r) => {
                let v = self.rhs(&r)?;
                self.locals.push(v);
                self.pc += 1;
                Ok(())
            }
            Instr::Call(f, args) => {
                let callee = self.atom(&f)?;
                let args = self.atoms(&args)?;
                self.push_ret();
                self.apply(callee, args)
            }
            Instr::Tail(f, args) => {
                let callee = self.atom(&f)?;
                let args = self.atoms(&args)?;
                self.apply(callee, args)
            }
            Instr::CallFn(f, given) => {
                let given = self.atoms(&given)?;
                self.push_ret();
                self.call_fn(f, &[], given)
            }
            Instr::TailFn(f, given) => {
                let given = self.atoms(&given)?;
                self.call_fn(f, &[], given)
            }
            Instr::Stuck => self.fault("reached Instr::Stuck (non-exhaustive match)"),
            Instr::Block(skip) => {
                self.frames.push(MiriFrame::Block { pc: self.pc + 1 + skip, keep: self.locals.len() });
                self.pc += 1;
                Ok(())
            }
            Instr::Repeat { ret, ops, caps, skip } => {
                let caps = self.atoms(&caps)?;
                let handler = Rc::new(MiriHandler { ret, ops, caps });
                let id = self.labels;
                self.labels += 1;
                self.frames.push(MiriFrame::Ret {
                    code: self.code,
                    pc: self.pc + 1 + skip,
                    locals: self.locals.clone(),
                });
                self.frames.push(MiriFrame::Loop {
                    id,
                    handler,
                    code: self.code,
                    pc: self.pc + 1,
                    keep: self.locals.len(),
                });
                self.pc += 1;
                Ok(())
            }
            Instr::Restart(args, caps) => {
                let vals = self.atoms(&args)?;
                let keep = vals.len() + caps;
                for (i, v) in vals.into_iter().enumerate() {
                    if i < self.locals.len() {
                        self.locals[i] = v;
                    } else {
                        self.locals.push(v);
                    }
                }
                self.locals.truncate(keep);
                self.pc = 0;
                Ok(())
            }
            Instr::Ret(a) => {
                let v = self.atom(&a)?;
                self.deliver(v)
            }
            Instr::Handle { ret, ops, caps, thunk, tail } => {
                let caps = self.atoms(&caps)?;
                let callee = self.atom(&thunk)?;
                if !matches!(callee, MiriValue::Clo(_)) {
                    return self.fault("Handle thunk must be a closure");
                }
                if !tail {
                    self.push_ret();
                }
                let handler = Rc::new(MiriHandler { ret, ops, caps });
                let id = self.labels;
                self.labels += 1;
                self.frames.push(MiriFrame::Handler { id, handler });
                self.apply(callee, Vec::new())
            }
            Instr::Raise(op, args) => {
                let args = self.atoms(&args)?;
                let (_, id, handler, arm) = self.find_handler(op)?;
                let after = MiriAfter::Invoke { func: arm, caps: handler.caps.clone(), args };
                self.leave(Target::Handler(id), after)
            }
            Instr::Perform(op, args) => {
                let mut args = self.atoms(&args)?;
                let (at, _, handler, arm) = self.find_handler(op)?;
                let mut segment = self.frames.split_off(at);
                let locals = std::mem::take(&mut self.locals);
                segment.push(MiriFrame::Ret { code: self.code, pc: self.pc + 1, locals });
                args.push(MiriValue::Cont(self.conts.len()));
                self.conts.push(Some(segment));
                self.call_fn(arm, &handler.caps, args)
            }
            Instr::Label { thunk, tail } => {
                let callee = self.atom(&thunk)?;
                if !tail {
                    self.push_ret();
                }
                let id = self.labels;
                self.labels += 1;
                self.frames.push(MiriFrame::Label(id));
                self.apply(callee, vec![MiriValue::Label(id)])
            }
            Instr::Guard { cleanup, thunk, tail } => {
                let MiriValue::Clo(c) = self.atom(&cleanup)? else {
                    return self.fault("Guard cleanup must be a closure");
                };
                let callee = self.atom(&thunk)?;
                if !matches!(callee, MiriValue::Clo(_)) {
                    return self.fault("Guard thunk must be a closure");
                }
                if !tail {
                    self.push_ret();
                }
                self.frames.push(MiriFrame::Guard { func: c.func, caps: c.caps.clone() });
                self.apply(callee, Vec::new())
            }
            Instr::Cell { init, thunk, tail, lay } => {
                let value = self.atom(&init)?;
                let callee = self.atom(&thunk)?;
                let loc = self.loc();
                if !tail {
                    self.push_ret();
                }
                let (ptr, cell_size) = match lay {
                    Some(l) => {
                        let sz = l.size;
                        let ptr = self
                            .checker
                            .alloc_cell_bytes(l.size, l.align.max(1), loc)
                            .map_err(MiriStop::Error)?;
                        self.lay_write(ptr, &l.lay, value)?;
                        (ptr, Some(sz))
                    }
                    None => (self.checker.alloc_cell_value(Some(value), loc), Some(1)),
                };
                let alloc_id = ptr.prov.unwrap().alloc_id;
                self.frames.push(MiriFrame::Cell(alloc_id));
                self.apply(
                    callee,
                    vec![MiriValue::Ref { addr: ptr.addr, prov: ptr.prov, path: None, ref_size: cell_size }],
                )
            }
            Instr::Lend { uniq, r, thunk, pre, post } => {
                let MiriValue::Ref { addr, prov, path, ref_size } = self.atom(&r)? else {
                    return self.fault("Lend target must be a reference");
                };
                let loc = self.loc();
                let kind = match uniq {
                    0 => BorrowKind::Shared,
                    1 => BorrowKind::Mut,
                    2 => BorrowKind::InteriorMut,
                    _ => return self.fault(format!("unknown borrow kind {uniq}")),
                };
                let retagged = self
                    .checker
                    .retag(MiriPointer { addr, prov }, kind, ref_size, loc.clone())
                    .map_err(MiriStop::Error)?;
                let prot_range = self
                    .checker
                    .protect_tag(retagged, ref_size, &loc)
                    .map_err(MiriStop::Error)?;
                let callee = self.atom(&thunk)?;
                let mut args = self.atoms(&pre)?;
                args.push(MiriValue::Ref { addr: retagged.addr, prov: retagged.prov, path, ref_size });
                args.extend(self.atoms(&post)?);
                self.push_ret();
                if self.checker.config().tree_borrows {
                    if let Some(rp) = retagged.prov {
                        self.frames.push(MiriFrame::Protector {
                            alloc_id: rp.alloc_id,
                            tag: rp.tag,
                            range: prot_range,
                        });
                    }
                }
                self.labels += 1;
                self.apply(callee, args)
            }
            Instr::Cancel(k) => {
                let id = match self.atom(&k)? {
                    MiriValue::Cont(id) => id,
                    MiriValue::Clo(c) if self.drops.contains_key(&c.func) => {
                        let d = self.drops[&c.func];
                        let caps = c.caps.clone();
                        self.push_ret();
                        return self.call_fn(d, &[], caps);
                    }
                    MiriValue::Clo(_) | MiriValue::Label(_) => {
                        self.locals.push(MiriValue::unit());
                        self.pc += 1;
                        return Ok(());
                    }
                    _ => return self.fault("invalid argument to Cancel"),
                };
                let segment = self.conts.get_mut(id).and_then(Option::take).ok_or_else(|| {
                    MiriStop::Error(MiriError::RuntimeFault {
                        message: format!("continuation #{id} already consumed or invalid"),
                        loc: self.loc(),
                    })
                })?;
                let scope = self.labels;
                self.labels += 1;
                self.push_ret();
                self.frames.push(MiriFrame::Label(scope));
                self.frames.push(MiriFrame::Yield(MiriValue::unit()));
                self.frames.extend(segment);
                self.leave(Target::Label(scope), MiriAfter::Yield(MiriValue::unit()))
            }
            Instr::Host(id, args) => {
                let args = self.atoms(&args)?;
                let result = match (id, args.as_slice()) {
                    (0, [v]) => {
                        let line = miri_show(&self.names, v);
                        let _ = writeln!(self.output, "{line}");
                        MiriValue::unit()
                    }
                    (1, []) => match next_number(&mut self.input) {
                        Some(n) => MiriValue::data(0, vec![MiriValue::int(1), MiriValue::int(i128::from(n))]),
                        None => MiriValue::data(0, vec![MiriValue::int(0), MiriValue::int(0)]),
                    },
                    (2, _) => {
                        return self.fault("foreign C FFI calls are not supported under strict --miri checking");
                    }
                    (6, [v, _]) => {
                        let idx = self.shared_cells.len();
                        self.shared_cells.push(Some(v.clone()));
                        MiriValue::int(idx as i128)
                    }
                    (7, [MiriValue::Int { val: at, .. }, _]) => {
                        let loc = self.loc();
                        let idx = usize::try_from(*at).map_err(|_| {
                            MiriStop::Error(MiriError::RuntimeFault { message: "bad shared cell index".into(), loc: loc.clone() })
                        })?;
                        self.shared_cells
                            .get_mut(idx)
                            .and_then(Option::take)
                            .ok_or_else(|| MiriStop::Error(MiriError::RuntimeFault {
                                message: format!("shared cell #{idx} empty or out of bounds"),
                                loc,
                            }))?
                    }
                    (8, [MiriValue::Int { val: at, .. }, v, _]) => {
                        let loc = self.loc();
                        let idx = usize::try_from(*at).map_err(|_| {
                            MiriStop::Error(MiriError::RuntimeFault { message: "bad shared cell index".into(), loc: loc.clone() })
                        })?;
                        let slot = self.shared_cells.get_mut(idx).ok_or_else(|| {
                            MiriStop::Error(MiriError::RuntimeFault {
                                message: format!("shared cell #{idx} out of bounds"),
                                loc,
                            })
                        })?;
                        *slot = Some(v.clone());
                        MiriValue::unit()
                    }
                    (9, [v, MiriValue::Int { val: i, .. }]) => {
                        let name = match v {
                            MiriValue::Clo(c) => self.fn_names.get(c.func).cloned().unwrap_or_default(),
                            _ => String::new(),
                        };
                        let code = if *i >= 0 {
                            name.chars().nth(*i as usize).map(|c| c as i128).unwrap_or(-1)
                        } else {
                            -1
                        };
                        MiriValue::data(0, vec![MiriValue::int(code), v.clone()])
                    }
                    (10, []) => MiriValue::unit(),
                    (14, [v]) => v.clone(),
                    (21, [MiriValue::Int { val: code, .. }]) => {
                        self.line
                            .push(u32::try_from(*code).ok().and_then(char::from_u32).unwrap_or('\u{FFFD}'));
                        MiriValue::unit()
                    }
                    (22, []) => {
                        let line = std::mem::take(&mut self.line);
                        let _ = writeln!(self.output, "{line}");
                        MiriValue::unit()
                    }
                    (37, []) => MiriValue::int(1),
                    (38, []) => MiriValue::int(1),
                    (39, []) => MiriValue::unit(),
                    (40, [a, b]) => {
                        let (a, b) = (a.clone(), b.clone());
                        self.call_nested(a, Vec::new())?;
                        self.call_nested(b, Vec::new())?;
                        MiriValue::unit()
                    }
                    (41, [MiriValue::Int { val: scope, .. }, task]) => {
                        let scope = usize::try_from(*scope).map_err(|_| {
                            MiriStop::Error(MiriError::RuntimeFault { message: "bad scope id".into(), loc: self.loc() })
                        })?;
                        self.scopes.entry(scope).or_default().push_back(task.clone());
                        MiriValue::unit()
                    }
                    (42, [MiriValue::Int { val: scope, .. }]) => {
                        let scope = usize::try_from(*scope).map_err(|_| {
                            MiriStop::Error(MiriError::RuntimeFault { message: "bad scope id".into(), loc: self.loc() })
                        })?;
                        while let Some(task) = self.scopes.get_mut(&scope).and_then(VecDeque::pop_front) {
                            self.call_nested(task, Vec::new())?;
                        }
                        self.scopes.remove(&scope);
                        MiriValue::unit()
                    }
                    _ => return self.fault(format!("unsupported host operation {id} under Miri")),
                };
                self.locals.push(result);
                self.pc += 1;
                Ok(())
            }
            Instr::TestCtor(pl, tag, arity, fail) => {
                let holds = match self.place(&pl)? {
                    MiriValue::Data(d) => d.tag == tag && d.fields.len() == arity,
                    _ => false,
                };
                self.pc = if holds { self.pc + 1 } else { fail };
                Ok(())
            }
            Instr::TestInt(pl, n, fail) => {
                let holds = matches!(self.place(&pl)?, MiriValue::Int { val: m, .. } if m == n);
                self.pc = if holds { self.pc + 1 } else { fail };
                Ok(())
            }
            Instr::Mem(op, args) => {
                let args = self.atoms(&args)?;
                let result = self.mem(op, args)?;
                self.locals.push(result);
                self.pc += 1;
                Ok(())
            }
        }
    }

    fn run(mut self) -> Result<MiriRunResult, MiriError> {
        let final_val = loop {
            match self.step() {
                Ok(()) => {}
                Err(MiriStop::Halt(v)) => break v,
                Err(MiriStop::Error(e)) => return Err(e),
            }
        };
        if self.checker.config().check_leaks {
            self.checker.check_leaks()?;
        }
        let mut stats = self.checker.stats();
        stats.steps = self.steps;
        let value = miri_show(&self.names, &final_val);
        let output = String::from_utf8_lossy(&self.output).into_owned();
        Ok(MiriRunResult { value, output, stats })
    }
}

// ---------------------------------------------------------------- display helpers

fn miri_text_of(names: &[String], v: &MiriValue) -> Option<String> {
    let mut out = String::new();
    let mut at = v;
    loop {
        let MiriValue::Data(d) = at else { return None };
        match (ctor_name(names, d.tag)?, d.fields.as_slice()) {
            ("%end", []) => return Some(out),
            ("%char", [MiriValue::Int { val: code, .. }, rest]) => {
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

fn miri_show(names: &[String], v: &MiriValue) -> String {
    match miri_text_of(names, v) {
        Some(text) => text,
        None => miri_show_inner(names, v),
    }
}

fn miri_show_inner(names: &[String], v: &MiriValue) -> String {
    match v {
        MiriValue::Int { val: n, .. } => n.to_string(),
        MiriValue::Data(d) => {
            if let Some(text) = miri_text_of(names, v) {
                return quoted(&text);
            }
            let args: Vec<String> = d.fields.iter().map(|f| miri_show_inner(names, f)).collect();
            let args = args.join(", ");
            if d.tag == 0 {
                return format!("({args})");
            }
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
        MiriValue::Clo(c) => format!("<fn {}>", c.func),
        MiriValue::Cont(id) => format!("<resumption {id}>"),
        MiriValue::Label(id) => format!("<label {id}>"),
        MiriValue::Ref { addr, .. } => format!("<ref {addr}>"),
    }
}

// ---------------------------------------------------------------- public entry points

/// Execute a Glorious bytecode or loaded image under strict Miri UB checking with default config.
pub fn run_miri(bytes: &[u8]) -> Result<MiriRunResult, MiriError> {
    run_miri_with_config(bytes, VecDeque::new(), MiriConfig::default())
}

/// Execute a Glorious bytecode or loaded image under strict Miri UB checking with custom input and config.
pub fn run_miri_with_config(
    bytes: &[u8],
    input: VecDeque<String>,
    config: MiriConfig,
) -> Result<MiriRunResult, MiriError> {
    let program = decode_any(bytes).map_err(|msg| MiriError::RuntimeFault {
        message: msg,
        loc: Location::synthetic("<decode>"),
    })?;
    run_program_miri(program, input, config)
}

/// Execute an already-decoded [`Program`] under strict Miri UB checking.
pub(crate) fn run_program_miri(
    program: Program,
    input: VecDeque<String>,
    config: MiriConfig,
) -> Result<MiriRunResult, MiriError> {
    MiriVm::new(program, input, config).run()
}

// ---------------------------------------------------------------- unit tests

#[cfg(test)]
mod tests {
    use super::*;

    fn make_program(
        codes: Vec<Vec<Instr>>,
        fn_names: Vec<&str>,
        statics: Vec<Vec<u8>>,
    ) -> Program {
        let main = codes.len() - 1;
        let starts = codes.iter().map(|_| None).collect();
        Program {
            names: Vec::new(),
            codes,
            starts,
            main,
            drops: HashMap::new(),
            fn_names: fn_names.into_iter().map(String::from).collect(),
            statics,
            static_at: Vec::new(),
            lays: Vec::new(),
            boxes: Vec::new(),
        }
    }

    fn run_prog(prog: Program, check_leaks: bool) -> Result<MiriRunResult, MiriError> {
        let bytes = image::write(&prog);
        run_miri_with_config(
            &bytes,
            VecDeque::new(),
            MiriConfig { check_leaks, strict_pointer_offset: true, tree_borrows: true },
        )
    }

    // ---- 1. InitMask & Allocation Metadata ----

    #[test]
    fn init_mask_multiword_and_snapshot() {
        let mut mask = InitMask::new(200, false);
        assert_eq!(mask.len(), 200);
        assert!(!mask.is_empty());
        assert_eq!(mask.first_uninit(0, 200), Some(0));

        mask.set_range(0, 130, true);
        assert!(mask.is_range_init(0, 130));
        assert_eq!(mask.first_uninit(0, 200), Some(130));

        mask.set_init(64, false);
        assert_eq!(mask.first_uninit(0, 130), Some(64));

        let snap = mask.snapshot(60, 10);
        assert_eq!(snap.len(), 10);
        assert!(snap[3]);
        assert!(!snap[4]);
        assert!(snap[5]);

        mask.apply_snapshot(150, &snap);
        assert!(mask.is_init(153));
        assert!(!mask.is_init(154));
        assert!(mask.is_init(155));

        let full = InitMask::new(70, true);
        assert!(full.is_range_init(0, 70));
        assert!(!full.is_init(70));
    }

    #[test]
    fn alloc_ids_are_monotonic_and_addresses_never_reused() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "test_alloc", 1);
        let p1 = c.alloc_heap(16, 8, true, loc.clone()).unwrap();
        let id1 = p1.prov.unwrap().alloc_id;
        c.free_heap(p1, loc.clone()).unwrap();

        let p2 = c.alloc_heap(16, 8, true, loc.clone()).unwrap();
        let id2 = p2.prov.unwrap().alloc_id;
        assert_eq!(id1, AllocId(1));
        assert_eq!(id2, AllocId(2));
        assert_ne!(p1.addr, p2.addr);
        assert!(!c.get_alloc(id1).unwrap().live);
        assert!(c.get_alloc(id2).unwrap().live);
    }

    // ---- 2. Use-After-Free (UAF) ----

    #[test]
    fn uaf_heap_read_bits_detected_with_location() {
        // pc 0: p = alloc(8, 8)
        // pc 1: write_bits(p, 64, 123)
        // pc 2: free(p)
        // pc 3: read_bits(p, 64)  <-- UAF at pc 3
        // pc 4: ret(v)
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(0), Atom::Int(64), Atom::Int(123)]),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(0), Atom::Int(64)]),
                Instr::Ret(Atom::Var(3)),
            ]],
            vec!["uaf_read_fn"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        match &err {
            MiriError::UseAfterFree { alloc_id, alloc_kind, access, alloc_loc, free_loc, loc, .. } => {
                assert_eq!(*alloc_id, AllocId(1));
                assert_eq!(*alloc_kind, AllocKind::Heap);
                assert_eq!(*access, AccessKind::Read);
                assert_eq!(alloc_loc.pc, 0);
                assert_eq!(free_loc.pc, 2);
                assert_eq!(loc.pc, 3);
                assert_eq!(loc.func_name, "uaf_read_fn");
            }
            other => panic!("expected UseAfterFree, got {other:?}"),
        }
        let msg = err.to_string();
        assert!(msg.contains("AllocId(1)"));
        assert!(msg.contains("uaf_read_fn"));
        assert!(msg.contains("pc 3"));
    }

    #[test]
    fn uaf_heap_write_bits_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(0), Atom::Int(64), Atom::Int(7)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["uaf_write"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UseAfterFree { alloc_id: AllocId(1), access: AccessKind::Write, .. }
        ));
    }

    #[test]
    fn uaf_heap_deref_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Mem(MemOp::Deref, vec![Atom::Int(0), Atom::Var(0), Atom::Int(0)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["uaf_deref"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UseAfterFree { alloc_id: AllocId(1), access: AccessKind::Deref, .. }
        ));
    }

    #[test]
    fn uaf_after_realloc_old_pointer_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::Realloc, vec![Atom::Var(0), Atom::Int(16), Atom::Int(8)]),
                // Old pointer var(0) is now freed!
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(0), Atom::Int(64)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["uaf_realloc_old"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UseAfterFree { alloc_id: AllocId(1), access: AccessKind::Read, .. }
        ));
    }

    #[test]
    fn uaf_scoped_value_cell_escape_detected() {
        // fn 0 (thunk): takes cell ref (var 0) and escapes it by returning it!
        // fn 1 (main): creates closure for fn 0, creates Cell(42, thunk), then loads escaped ref!
        let prog = make_program(
            vec![
                vec![Instr::Ret(Atom::Var(0))],
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Cell { init: Atom::Int(42), thunk: Atom::Var(0), tail: false, lay: None },
                    Instr::Mem(MemOp::Load, vec![Atom::Var(1)]),
                    Instr::Ret(Atom::Var(2)),
                ],
            ],
            vec!["escape_thunk", "main"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UseAfterFree {
                alloc_id: AllocId(1),
                alloc_kind: AllocKind::Cell,
                access: AccessKind::Read,
                ..
            }
        ));
    }

    #[test]
    fn uaf_laid_cell_address_escape_detected() {
        // fn 0 (thunk): takes laid cell ref (var 0), takes AddressOf(ref, tag=0) -> Data(0, [Int(addr)]), returns field 0
        // fn 1 (main): creates laid Cell(99, thunk), then ReadBits on escaped address!
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let prog = make_program(
            vec![
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),
                    Instr::Ret(Atom::Var(2)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Cell { init: Atom::Int(99), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Mem(MemOp::ReadBits, vec![Atom::Var(1), Atom::Int(64)]),
                    Instr::Ret(Atom::Var(2)),
                ],
            ],
            vec!["escape_addr", "main"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UseAfterFree {
                alloc_id: AllocId(1),
                alloc_kind: AllocKind::Cell,
                access: AccessKind::Read,
                ..
            }
        ));
    }

    // ---- 3. Double-Free ----

    #[test]
    fn double_free_detected_with_locations() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["dbl_free"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        match &err {
            MiriError::DoubleFree { alloc_id, alloc_loc, first_free_loc, loc, .. } => {
                assert_eq!(*alloc_id, AllocId(1));
                assert_eq!(alloc_loc.pc, 0);
                assert_eq!(first_free_loc.pc, 1);
                assert_eq!(loc.pc, 2);
                assert_eq!(loc.func_name, "dbl_free");
            }
            other => panic!("expected DoubleFree, got {other:?}"),
        }
        assert!(err.to_string().contains("miri::double-free"));
    }

    #[test]
    fn free_static_or_interior_pointer_rejected() {
        let prog_static = make_program(
            vec![vec![
                Instr::Mem(MemOp::StaticAt, vec![Atom::Int(0)]),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["free_static"],
            vec![vec![1, 2, 3, 4]],
        );
        let err = run_prog(prog_static, false).unwrap_err();
        assert!(matches!(err, MiriError::InvalidProvenance { access: AccessKind::Free, .. }));

        let prog_interior = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(8)])),
                Instr::Mem(MemOp::Free, vec![Atom::Var(1)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["free_interior"],
            vec![],
        );
        let err = run_prog(prog_interior, false).unwrap_err();
        assert!(matches!(err, MiriError::InvalidProvenance { access: AccessKind::Free, .. }));
    }

    // ---- 4. Out-of-Bounds (OOB) ----

    #[test]
    fn oob_read_past_end_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(8)])),
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(1), Atom::Int(64)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["oob_read"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::OutOfBounds { alloc_id: Some(AllocId(1)), access: AccessKind::Read, alloc_size: 8, .. }
        ));
    }

    #[test]
    fn oob_partial_overlap_past_end_detected() {
        // Alloc 8 bytes, try to write 4 bytes at offset 6 (aligned? no -> try 4 bytes at offset 4 OK, 8 bytes at offset 4 -> OOB!).
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(4)])),
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(1), Atom::Int(64), Atom::Int(1)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["oob_span"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::OutOfBounds { alloc_id: Some(AllocId(1)), access: AccessKind::Write, .. }
        ));
    }

    #[test]
    fn oob_pointer_offset_past_end_and_negative_detected() {
        // Offset stepping past [0, 8)
        let prog_hi = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Op(Rhs::Construct(1, vec![Atom::Var(0)])),
                Instr::Mem(MemOp::Offset, vec![Atom::Var(1), Atom::Int(8)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["oob_offset_hi"],
            vec![],
        );
        let err = run_prog(prog_hi, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::OutOfBounds { alloc_id: Some(AllocId(1)), access: AccessKind::Offset, .. }
        ));

        // Negative offset stepping before 0
        let prog_lo = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Op(Rhs::Construct(1, vec![Atom::Var(0)])),
                Instr::Mem(MemOp::Offset, vec![Atom::Var(1), Atom::Int(-4)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["oob_offset_lo"],
            vec![],
        );
        let err = run_prog(prog_lo, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::OutOfBounds { alloc_id: Some(AllocId(1)), access: AccessKind::Offset, .. }
        ));
    }

    #[test]
    fn oob_fixed_array_index_and_copy_detected() {
        let prog_arr = make_program(
            vec![vec![
                Instr::Op(Rhs::Prim(Prim::FixedOf, vec![Atom::Int(7), Atom::Int(3)])),
                Instr::Op(Rhs::Prim(Prim::FixedGet, vec![Atom::Var(0), Atom::Int(3)])),
                Instr::Ret(Atom::Var(1)),
            ]],
            vec!["oob_fixed"],
            vec![],
        );
        let err = run_prog(prog_arr, false).unwrap_err();
        assert!(matches!(err, MiriError::OutOfBounds { access: AccessKind::Index, alloc_size: 3, .. }));

        let prog_copy = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(4), Atom::Int(8)]),
                Instr::Mem(MemOp::Copy, vec![Atom::Var(1), Atom::Var(0), Atom::Int(8)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["oob_copy"],
            vec![],
        );
        let err = run_prog(prog_copy, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::OutOfBounds { alloc_id: Some(AllocId(2)), access: AccessKind::CopyDst, .. }
        ));
    }

    // ---- 5. Provenance Violations ----

    #[test]
    fn provenance_forged_integer_and_null_deref_detected() {
        let prog_forged = make_program(
            vec![vec![
                Instr::Mem(MemOp::ReadBits, vec![Atom::Int(0x1_0000_0000), Atom::Int(64)]),
                Instr::Ret(Atom::Var(0)),
            ]],
            vec!["forged_read"],
            vec![],
        );
        let err = run_prog(prog_forged, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance { access: AccessKind::Read, expected_alloc: None, .. }
        ));

        let prog_null = make_program(
            vec![vec![
                Instr::Mem(MemOp::Deref, vec![Atom::Int(0), Atom::Int(0), Atom::Int(0)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["null_deref"],
            vec![],
        );
        let err = run_prog(prog_null, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance { access: AccessKind::Deref, expected_alloc: None, .. }
        ));
    }

    #[test]
    fn provenance_cross_allocation_forging_detected() {
        // Compute exact numeric address of AllocId(2) while keeping AllocId(1)'s provenance!
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "cross_alloc", 1);
        let a = c.alloc_heap(16, 8, true, loc.clone()).unwrap();
        let b = c.alloc_heap(16, 8, true, loc.clone()).unwrap();
        let fake_b_with_a_prov = MiriPointer { addr: b.addr, prov: a.prov };
        let err = c.read_bytes(fake_b_with_a_prov, 8, 8, AccessKind::Read, loc).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance {
                expected_alloc: Some(AllocId(1)),
                target_alloc: Some(AllocId(2)),
                ..
            }
        ));
    }

    #[test]
    fn provenance_mixing_in_arithmetic_and_memory_detected() {
        // Adding two pointers
        let prog_add = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Var(1)])),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["mix_add"],
            vec![],
        );
        let err = run_prog(prog_add, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance {
                expected_alloc: Some(AllocId(1)),
                target_alloc: Some(AllocId(2)),
                ..
            }
        ));

        // Subtracting two pointers from different allocations
        let prog_sub = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Sub, 64), vec![Atom::Var(0), Atom::Var(1)])),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["mix_sub"],
            vec![],
        );
        let err = run_prog(prog_sub, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance {
                expected_alloc: Some(AllocId(1)),
                target_alloc: Some(AllocId(2)),
                ..
            }
        ));

        // Mixing half of pointer A and half of pointer B in memory via Copy, then reading 8 bytes
        let prog_mem_mix = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),   // var 0: A (AllocId 1)
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),   // var 1: B (AllocId 2)
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),  // var 2: buf (AllocId 3)
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(2), Atom::Int(64), Atom::Var(0)]), // buf[0..8] = A
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(2), Atom::Int(8)])), // var 4: buf+8
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(4), Atom::Int(64), Atom::Var(1)]), // buf[8..16] = B
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(2), Atom::Int(4)])), // var 6: buf+4
                Instr::Mem(MemOp::Copy, vec![Atom::Var(6), Atom::Var(4), Atom::Int(4)]), // buf[4..8] = B[0..4]
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(2), Atom::Int(64)]), // mixed provenance!
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["mix_mem"],
            vec![],
        );
        let err = run_prog(prog_mem_mix, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance {
                expected_alloc: Some(AllocId(1)),
                target_alloc: Some(AllocId(2)),
                ..
            }
        ));
    }

    #[test]
    fn provenance_deref_base_mismatch_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]), // var 0: A
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]), // var 1: B
                Instr::Op(Rhs::Construct(1, vec![Atom::Var(0)])),           // var 2: PtrMut(A)
                Instr::Mem(MemOp::Deref, vec![Atom::Var(2), Atom::Var(1), Atom::Int(0)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["deref_mismatch"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::InvalidProvenance {
                access: AccessKind::Deref,
                expected_alloc: Some(AllocId(1)),
                target_alloc: Some(AllocId(2)),
                ..
            }
        ));
    }

    // ---- 6. Alignment Violations ----

    #[test]
    fn unaligned_read_and_write_detected() {
        let prog_read = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(1)])),
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(1), Atom::Int(64)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["unaligned_read"],
            vec![],
        );
        let err = run_prog(prog_read, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UnalignedAccess {
                alloc_id: AllocId(1),
                access: AccessKind::Read,
                required_align: 8,
                ..
            }
        ));

        let prog_write = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(2)])),
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(1), Atom::Int(32), Atom::Int(99)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["unaligned_write"],
            vec![],
        );
        let err = run_prog(prog_write, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UnalignedAccess {
                alloc_id: AllocId(1),
                access: AccessKind::Write,
                required_align: 4,
                ..
            }
        ));
    }

    #[test]
    fn unaligned_laid_struct_and_atomic_detected() {
        let lay_u64 = Rc::new(Lay::Int(8, false));
        let prog_lay = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(4)])),
                Instr::Mem(MemOp::LoadL(lay_u64), vec![Atom::Var(1)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["unaligned_lay"],
            vec![],
        );
        let err = run_prog(prog_lay, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UnalignedAccess { required_align: 8, .. }
        ));

        let lay_u32 = Rc::new(Lay::Int(4, false));
        let prog_atomic = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(2)])),
                Instr::Mem(MemOp::AtomicL(0, lay_u32), vec![Atom::Var(1), Atom::Int(4)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["unaligned_atomic"],
            vec![],
        );
        let err = run_prog(prog_atomic, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UnalignedAccess { access: AccessKind::Atomic, required_align: 4, .. }
        ));
    }

    // ---- 7. Uninitialized Reads ----

    #[test]
    fn uninitialized_read_from_alloc_unset_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::AllocUnset, vec![Atom::Int(16), Atom::Int(8)]),
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(0), Atom::Int(64)]),
                Instr::Ret(Atom::Var(1)),
            ]],
            vec!["uninit_read"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UninitializedRead {
                alloc_id: AllocId(1),
                offset: 0,
                access_size: 8,
                first_uninit_offset: 0,
                ..
            }
        ));
    }

    #[test]
    fn uninitialized_partial_write_then_wider_read_reports_exact_offset() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::AllocUnset, vec![Atom::Int(8), Atom::Int(8)]),
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(0), Atom::Int(32), Atom::Int(0x11223344)]),
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(0), Atom::Int(64)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["uninit_partial"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UninitializedRead {
                alloc_id: AllocId(1),
                offset: 0,
                access_size: 8,
                first_uninit_offset: 4,
                ..
            }
        ));
    }

    #[test]
    fn uninitialized_realloc_unset_grown_tail_detected() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]), // zeroed [0..8)
                Instr::Mem(MemOp::ReallocUnset, vec![Atom::Var(0), Atom::Int(16), Atom::Int(8)]), // [8..16) uninit!
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(1), Atom::Int(64)]), // reading [0..8) OK
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(1), Atom::Int(8)])),
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(3), Atom::Int(64)]), // reading [8..16) UNINIT!
                Instr::Ret(Atom::Var(4)),
            ]],
            vec!["uninit_realloc_tail"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UninitializedRead {
                alloc_id: AllocId(2),
                offset: 8,
                access_size: 8,
                first_uninit_offset: 8,
                ..
            }
        ));
    }

    #[test]
    fn uninitialized_propagates_through_copy() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::AllocUnset, vec![Atom::Int(8), Atom::Int(8)]), // var 0: uninit
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),      // var 1: zeroed
                Instr::Mem(MemOp::Copy, vec![Atom::Var(1), Atom::Var(0), Atom::Int(8)]), // copies uninit!
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(1), Atom::Int(64)]),  // UNINIT!
                Instr::Ret(Atom::Var(3)),
            ]],
            vec!["uninit_copy"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UninitializedRead { alloc_id: AllocId(2), first_uninit_offset: 0, .. }
        ));
    }

    #[test]
    fn uninitialized_padding_byte_in_laid_cell_detected() {
        // Struct { a: u8 @ 0, b: i64 @ 8 } -> bytes 1..8 are uninitialized padding!
        let laid = Rc::new(Laid {
            size: 16,
            align: 8,
            lay: Lay::Fields(0, vec![(0, Lay::Int(1, false)), (8, Lay::Int(8, true))]),
        });
        let prog = make_program(
            vec![
                // fn 0 (thunk): var 0 is cell ref; get addr, read padding byte at +1!
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),
                    Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(2), Atom::Int(1)])),
                    Instr::Mem(MemOp::ReadBits, vec![Atom::Var(3), Atom::Int(-8)]),
                    Instr::Ret(Atom::Var(4)),
                ],
                // fn 1 (main): construct (7, 999), run Cell with laid struct
                vec![
                    Instr::Op(Rhs::Construct(0, vec![Atom::Int(7), Atom::Int(999)])),
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Cell { init: Atom::Var(0), thunk: Atom::Var(1), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(2)),
                ],
            ],
            vec!["read_pad", "main"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UninitializedRead { first_uninit_offset: 1, .. }
        ));
    }

    #[test]
    fn uninitialized_value_cell_api_detected() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "cell_api", 1);
        let p = c.alloc_cell_value(None, loc.clone());
        let err = c.read_value_cell(p, &loc).unwrap_err();
        assert!(matches!(err, MiriError::UninitializedRead { alloc_id: AllocId(1), .. }));

        c.write_value_cell(p, MiriValue::int(77), &loc).unwrap();
        let v = c.read_value_cell(p, &loc).unwrap();
        assert!(matches!(v, MiriValue::Int { val: 77, .. }));
    }

    // ---- 8. Memory Leak Detection ----

    #[test]
    fn memory_leak_detected_only_when_enabled() {
        let make_leaking = || {
            make_program(
                vec![vec![
                    Instr::Mem(MemOp::Alloc, vec![Atom::Int(24), Atom::Int(8)]),
                    Instr::Mem(MemOp::Alloc, vec![Atom::Int(40), Atom::Int(8)]),
                    Instr::Ret(Atom::Int(123)),
                ]],
                vec!["leaker"],
                vec![],
            )
        };

        // Without leak checking: passes cleanly and reports stats
        let ok = run_prog(make_leaking(), false).unwrap();
        assert_eq!(ok.value, "123");
        assert_eq!(ok.stats.live_heap_allocs, 2);
        assert_eq!(ok.stats.live_heap_bytes, 64);

        // With leak checking: fails with structured MemoryLeak summary
        let err = run_prog(make_leaking(), true).unwrap_err();
        match &err {
            MiriError::MemoryLeak { leaks, total_bytes } => {
                assert_eq!(leaks.len(), 2);
                assert_eq!(*total_bytes, 64);
                assert_eq!(leaks[0].alloc_id, AllocId(1));
                assert_eq!(leaks[0].size, 24);
                assert_eq!(leaks[1].alloc_id, AllocId(2));
                assert_eq!(leaks[1].size, 40);
            }
            other => panic!("expected MemoryLeak, got {other:?}"),
        }
        let msg = err.to_string();
        assert!(msg.contains("miri::memory-leak"));
        assert!(msg.contains("64 byte(s)"));
        assert!(msg.contains("AllocId(1)"));
        assert!(msg.contains("AllocId(2)"));
    }

    // ---- 9. Clean Valid Programs (Zero False Positives) ----

    #[test]
    fn valid_full_heap_lifecycle_passes_with_leak_check() {
        // Exercises: StaticAt, Alloc, AllocUnset (fully written), WriteBits (1,2,4,8B),
        // ReadBits, Offset, Copy (including overlapping intra-buffer copy!), Differ, Realloc, Free.
        let prog = make_program(
            vec![vec![
                // var 0: static block "ABCD"
                Instr::Mem(MemOp::StaticAt, vec![Atom::Int(0)]),
                // var 1: p1 = AllocUnset(16, 8)
                Instr::Mem(MemOp::AllocUnset, vec![Atom::Int(16), Atom::Int(8)]),
                // var 2: write 4 bytes at p1+0
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(1), Atom::Int(32), Atom::Int(0x44434241)]),
                // var 3: p1+4
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(1), Atom::Int(4)])),
                // var 4: write 4 bytes at p1+4
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(3), Atom::Int(32), Atom::Int(0x00000000)]),
                // var 5: read 8 bytes at p1+0 (both 4-byte halves initialized -> valid!)
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(1), Atom::Int(64)]),
                // var 6: differ(static0, p1, 4) -> 0 (equal "ABCD")
                Instr::Mem(MemOp::Differ, vec![Atom::Var(0), Atom::Var(1), Atom::Int(4)]),
                // var 7: overlapping copy inside p1: copy 4 bytes from p1+0 to p1+2
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(1), Atom::Int(2)])),
                // var 8: copy(p1+2, p1, 4)
                Instr::Mem(MemOp::Copy, vec![Atom::Var(7), Atom::Var(1), Atom::Int(4)]),
                // var 9: p2 = realloc(p1, 32, 8) (zero-initializes new tail [16..32))
                Instr::Mem(MemOp::Realloc, vec![Atom::Var(1), Atom::Int(32), Atom::Int(8)]),
                // var 10: Ptr(p2)
                Instr::Op(Rhs::Construct(1, vec![Atom::Var(9)])),
                // var 11: Offset(Ptr(p2), 24) -> valid within [0, 32)
                Instr::Mem(MemOp::Offset, vec![Atom::Var(10), Atom::Int(24)]),
                // var 12: extract address at p2+24
                Instr::Op(Rhs::Place(Place { var: 11, path: vec![0] })),
                // var 13: write 42 at p2+24
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(12), Atom::Int(64), Atom::Int(42)]),
                // var 14: read 42 back from p2+24
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(12), Atom::Int(64)]),
                // var 15: free(p2)
                Instr::Mem(MemOp::Free, vec![Atom::Var(9)]),
                // var 16: result = var(14) + var(6) == 42 + 0 == 42
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(14), Atom::Var(6)])),
                Instr::Ret(Atom::Var(16)),
            ]],
            vec!["main"],
            vec![b"ABCD".to_vec()],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "42");
        assert_eq!(res.stats.live_heap_allocs, 0);
        assert_eq!(res.stats.live_heap_bytes, 0);
    }

    #[test]
    fn valid_pointer_provenance_roundtrips_through_memory() {
        let prog = make_program(
            vec![vec![
                // var 0: target = alloc(8, 8)
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                // var 1: *target = 9001
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(0), Atom::Int(64), Atom::Int(9001)]),
                // var 2: slot = alloc(8, 8)
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(8), Atom::Int(8)]),
                // var 3: *slot = target (stores 8-byte pointer WITH provenance)
                Instr::Mem(MemOp::WriteBits, vec![Atom::Var(2), Atom::Int(64), Atom::Var(0)]),
                // var 4: reloaded_target = *slot (recovers pointer WITH provenance)
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(2), Atom::Int(64)]),
                // var 5: val = *reloaded_target
                Instr::Mem(MemOp::ReadBits, vec![Atom::Var(4), Atom::Int(64)]),
                // var 6: free(reloaded_target)
                Instr::Mem(MemOp::Free, vec![Atom::Var(4)]),
                // var 7: free(slot)
                Instr::Mem(MemOp::Free, vec![Atom::Var(2)]),
                Instr::Ret(Atom::Var(5)),
            ]],
            vec!["ptr_roundtrip"],
            vec![],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "9001");
        assert_eq!(res.stats.live_heap_allocs, 0);
    }

    #[test]
    fn valid_laid_struct_cell_focus_swap_atomics_and_effects() {
        let struct_lay = Rc::new(Lay::Fields(0, vec![(0, Lay::Int(1, false)), (8, Lay::Int(8, true))]));
        let laid = Rc::new(Laid { size: 16, align: 8, lay: (*struct_lay).clone() });
        let i64_lay = Rc::new(Lay::Int(8, true));

        let prog = make_program(
            vec![
                // fn 0 (cell body): var 0 is Ref to laid struct { u8 @ 0, i64 @ 8 }
                vec![
                    // var 1: focus field 1 (offset 8)
                    Instr::Mem(MemOp::FocusL(Rc::clone(&struct_lay)), vec![Atom::Var(0), Atom::Int(1)]),
                    // var 2: swap field 1 with 100 -> returns old value 55
                    Instr::Mem(MemOp::SwapL(Rc::clone(&i64_lay)), vec![Atom::Var(1), Atom::Int(100)]),
                    // var 3: load field 1 -> 100
                    Instr::Mem(MemOp::LoadL(Rc::clone(&i64_lay)), vec![Atom::Var(1)]),
                    // var 4: atomic fetch_add (+5) on field 1 -> returns old 100, stores 105
                    Instr::Mem(
                        MemOp::AtomicL(2, Rc::clone(&i64_lay)),
                        vec![Atom::Int(1), Atom::Var(1), Atom::Int(5), Atom::Int(4)],
                    ),
                    // var 5: atomic load on field 1 -> 105
                    Instr::Mem(MemOp::AtomicL(0, Rc::clone(&i64_lay)), vec![Atom::Var(1), Atom::Int(4)]),
                    // var 6: var(2) + var(5) == 55 + 105 == 160
                    Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(2), Atom::Var(5)])),
                    Instr::Ret(Atom::Var(6)),
                ],
                // fn 1 (main)
                vec![
                    Instr::Op(Rhs::Construct(0, vec![Atom::Int(1), Atom::Int(55)])),
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Cell { init: Atom::Var(0), thunk: Atom::Var(1), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(2)),
                ],
            ],
            vec!["cell_body", "main"],
            vec![],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "160");
        assert_eq!(res.stats.live_heap_allocs, 0);
    }

    #[test]
    fn valid_ahead_image_runs_via_run_miri() {
        let prog = make_program(
            vec![vec![
                Instr::Host(0, vec![Atom::Int(777)]),
                Instr::Ret(Atom::Int(777)),
            ]],
            vec!["main"],
            vec![],
        );
        let aot_bytes = ahead(&prog);
        let res = run_miri(&aot_bytes).unwrap();
        assert_eq!(res.value, "777");
        assert_eq!(res.output, "777\n");
    }

    #[test]
    fn valid_same_allocation_pointer_difference_allowed() {
        let prog = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(32), Atom::Int(8)]),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(24)])),
                Instr::Op(Rhs::Prim(Prim::Int(IntOp::Sub, 64), vec![Atom::Var(1), Atom::Var(0)])),
                Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                Instr::Ret(Atom::Var(2)),
            ]],
            vec!["ptr_diff"],
            vec![],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "24");
    }

    #[test]
    fn uaf_lend_on_escaped_cell_detected() {
        // fn 0 (escape): returns cell ref
        // fn 1 (borrower): takes ref, returns 0
        // fn 2 (main): Cell(10, fn0) -> escaped ref -> Lend(escaped_ref, fn1) -> UAF Borrow!
        let prog = make_program(
            vec![
                vec![Instr::Ret(Atom::Var(0))],
                vec![Instr::Ret(Atom::Int(0))],
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Cell { init: Atom::Int(10), thunk: Atom::Var(0), tail: false, lay: None },
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Lend { uniq: 0, r: Atom::Var(1), thunk: Atom::Var(2), pre: vec![], post: vec![] },
                    Instr::Ret(Atom::Var(3)),
                ],
            ],
            vec!["escape", "borrower", "main"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::UseAfterFree {
                alloc_id: AllocId(1),
                alloc_kind: AllocKind::Cell,
                access: AccessKind::Borrow,
                ..
            }
        ));
    }

    #[test]
    fn invalid_layout_non_pow2_or_negative_size_rejected() {
        let prog_align = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(3)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["bad_align"],
            vec![],
        );
        assert!(matches!(run_prog(prog_align, false), Err(MiriError::InvalidLayout { .. })));

        let prog_neg = make_program(
            vec![vec![
                Instr::Mem(MemOp::Alloc, vec![Atom::Int(-8), Atom::Int(8)]),
                Instr::Ret(Atom::Int(0)),
            ]],
            vec!["neg_size"],
            vec![],
        );
        assert!(matches!(run_prog(prog_neg, false), Err(MiriError::InvalidLayout { .. })));
    }

    #[test]
    fn valid_effects_handle_perform_and_guard_cleanup_with_cells() {
        // fn 0 (ret arm): takes v -> returns v + 1
        // fn 1 (op 7 arm): takes (x, k) -> resumes k with x * 2
        // fn 2 (body): performs op 7 with 20 -> gets 40 -> returns 40
        // fn 3 (cleanup): frees captured heap ptr (var 0)
        // fn 4 (guarded_body): runs Handle(fn0, [(7, fn1)], fn2)
        // fn 5 (main): allocs 16 bytes, installs Guard(cleanup(ptr), guarded_body) -> cleanup frees ptr -> 0 leaks!
        let prog = make_program(
            vec![
                vec![
                    Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(0), Atom::Int(1)])),
                    Instr::Ret(Atom::Var(1)),
                ],
                vec![
                    Instr::Op(Rhs::Prim(Prim::Int(IntOp::Mul, 64), vec![Atom::Var(0), Atom::Int(2)])),
                    Instr::Tail(Atom::Var(1), vec![Atom::Var(2)]),
                ],
                vec![
                    Instr::Perform(7, vec![Atom::Int(20)]),
                    Instr::Ret(Atom::Var(0)),
                ],
                vec![
                    Instr::Mem(MemOp::Free, vec![Atom::Var(0)]),
                    Instr::Ret(Atom::Var(1)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(2, vec![])),
                    Instr::Handle { ret: 0, ops: vec![(7, 1)], caps: vec![], thunk: Atom::Var(0), tail: true },
                ],
                vec![
                    Instr::Mem(MemOp::Alloc, vec![Atom::Int(16), Atom::Int(8)]),
                    Instr::Op(Rhs::Closure(3, vec![Atom::Var(0)])),
                    Instr::Op(Rhs::Closure(4, vec![])),
                    Instr::Guard { cleanup: Atom::Var(1), thunk: Atom::Var(2), tail: false },
                    Instr::Ret(Atom::Var(3)),
                ],
            ],
            vec!["ret_arm", "op_arm", "body", "cleanup", "guarded_body", "main"],
            vec![],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "41");
        assert_eq!(res.stats.live_heap_allocs, 0);
    }

    #[test]
    fn miri_error_display_messages_are_clear_and_structured() {
        let loc = Location::new(2, "my_fn", 14);
        let alloc_loc = Location::new(2, "my_fn", 3);
        let free_loc = Location::new(2, "my_fn", 9);

        let samples = [
            (
                MiriError::UseAfterFree {
                    alloc_id: AllocId(5),
                    alloc_kind: AllocKind::Heap,
                    access: AccessKind::Read,
                    addr: 0x100,
                    alloc_loc: alloc_loc.clone(),
                    free_loc: free_loc.clone(),
                    loc: loc.clone(),
                },
                "miri::use-after-free",
            ),
            (
                MiriError::DoubleFree {
                    alloc_id: AllocId(5),
                    addr: 0x100,
                    alloc_loc: alloc_loc.clone(),
                    first_free_loc: free_loc,
                    loc: loc.clone(),
                },
                "miri::double-free",
            ),
            (
                MiriError::OutOfBounds {
                    alloc_id: Some(AllocId(5)),
                    access: AccessKind::Write,
                    addr: 0x110,
                    access_size: 8,
                    alloc_base: 0x100,
                    alloc_size: 16,
                    loc: loc.clone(),
                },
                "miri::out-of-bounds",
            ),
            (
                MiriError::InvalidProvenance {
                    access: AccessKind::Deref,
                    addr: 0x0,
                    expected_alloc: None,
                    target_alloc: None,
                    reason: "null pointer".into(),
                    loc: loc.clone(),
                },
                "miri::invalid-provenance",
            ),
            (
                MiriError::UnalignedAccess {
                    alloc_id: AllocId(5),
                    access: AccessKind::Read,
                    addr: 0x103,
                    required_align: 8,
                    loc: loc.clone(),
                },
                "miri::unaligned-access",
            ),
            (
                MiriError::UninitializedRead {
                    alloc_id: AllocId(5),
                    access: AccessKind::Read,
                    offset: 0,
                    access_size: 8,
                    first_uninit_offset: 3,
                    loc: loc.clone(),
                },
                "miri::uninitialized-read",
            ),
            (
                MiriError::AliasingViolation {
                    alloc_id: AllocId(5),
                    tag: TagId::Derived(2),
                    conflicting_tag: Some(TagId::Derived(3)),
                    access: AccessKind::Read,
                    offset: 0,
                    access_size: 8,
                    permission: Permission::Disabled,
                    protected: false,
                    reason: "use of invalidated tag".into(),
                    loc: loc.clone(),
                },
                "miri::aliasing-violation",
            ),
            (
                MiriError::WriteThroughSharedRef {
                    alloc_id: AllocId(5),
                    tag: TagId::Derived(4),
                    shared_tag: TagId::Derived(2),
                    access: AccessKind::Write,
                    offset: 0,
                    access_size: 8,
                    reason: "cannot write through shared reference".into(),
                    loc: loc.clone(),
                },
                "miri::write-through-shared-ref",
            ),
            (
                MiriError::MemoryLeak {
                    leaks: vec![LeakedAlloc {
                        alloc_id: AllocId(5),
                        size: 32,
                        align: 8,
                        base: 0x100,
                        alloc_loc,
                    }],
                    total_bytes: 32,
                },
                "miri::memory-leak",
            ),
        ];

        for (err, tag) in samples {
            let s = err.to_string();
            assert!(s.contains(tag), "missing tag {tag} in:\n{s}");
            assert!(s.contains("my_fn"), "missing function name in:\n{s}");
        }
    }

    // ---- 10. Tree Borrows Aliasing & Provenance Verification ----

    #[test]
    fn tree_borrows_byte_perm_map_matches_reference_model() {
        let size = 32;
        let mut map = BytePermMap::new(size, Permission::Reserved { conflicted: false });
        let mut model = vec![Permission::Reserved { conflicted: false }; size];

        let ops = [
            (0usize, 8usize, Permission::Active),
            (8, 8, Permission::Frozen),
            (4, 8, Permission::Disabled),
            (20, 12, Permission::Active),
            (16, 4, Permission::Active),
            (0, 4, Permission::Disabled),
            (12, 4, Permission::Reserved { conflicted: true }),
            (0, 32, Permission::Frozen),
            (10, 6, Permission::Reserved { conflicted: true }),
        ];

        for (start, len, perm) in ops {
            map.set_range(start, len, perm);
            for slot in &mut model[start..start + len] {
                *slot = perm;
            }
            for i in 0..size {
                assert_eq!(map.get(i), model[i], "mismatch at byte {i} after ({start}, {len}, {perm})");
            }
            // Verify ranges_in covers [3, 25) cleanly with exact permissions.
            let mut covered = 3usize;
            for (s, e, p) in map.ranges_in(3, 22) {
                assert_eq!(s, covered);
                assert!(e > s);
                for i in s..e {
                    assert_eq!(p, model[i]);
                }
                covered = e;
            }
            assert_eq!(covered, 25);
        }

        map.clear_conflicted(0, size);
        for i in 10..16 {
            assert_eq!(map.get(i), Permission::Reserved { conflicted: false });
        }
    }

    #[test]
    fn tree_borrows_valid_shared_reborrows_concurrent_reads() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "shared_reads", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        c.write_bytes(root, &42u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();

        let s1 = c.retag_shared(root, Some(8), loc.clone()).unwrap();
        let s2 = c.retag_shared(root, Some(8), loc.clone()).unwrap();
        let s3 = c.retag_shared(s1, Some(8), loc.clone()).unwrap();

        assert_eq!(c.tag_permission(s1), Some(Permission::Frozen));
        assert_eq!(c.tag_permission(s2), Some(Permission::Frozen));
        assert_eq!(c.tag_permission(s3), Some(Permission::Frozen));

        let (b1, _) = c.read_bytes(s1, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        let (b2, _) = c.read_bytes(s2, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        let (b3, _) = c.read_bytes(s3, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        let (br, _) = c.read_bytes(root, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(b1, 42u64.to_le_bytes());
        assert_eq!(b2, 42u64.to_le_bytes());
        assert_eq!(b3, 42u64.to_le_bytes());
        assert_eq!(br, 42u64.to_le_bytes());
        c.free_heap(root, loc).unwrap();
    }

    #[test]
    fn tree_borrows_valid_two_phase_borrow_reserved_survives_foreign_read() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "two_phase", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        c.write_bytes(root, &10u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();

        // Reserve a mutable borrow `&mut x`.
        let r_mut = c.retag_mut(root, Some(8), loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r_mut), Some(Permission::Reserved { conflicted: false }));

        // Foreign read through `root` (and through a shared borrow `&x`) BEFORE `r_mut` writes.
        let s = c.retag_shared(root, Some(8), loc.clone()).unwrap();
        let (v1, _) = c.read_bytes(root, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        let (v2, _) = c.read_bytes(s, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(v1.try_into().unwrap()), 10);
        assert_eq!(u64::from_le_bytes(v2.try_into().unwrap()), 10);

        // Unprotected `Reserved` survives foreign reads!
        assert_eq!(c.tag_permission(r_mut), Some(Permission::Reserved { conflicted: false }));

        // Now `r_mut` performs its first write -> transitions `Reserved -> Active` (and disables `s`).
        c.write_bytes(r_mut, &99u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r_mut), Some(Permission::Active));
        assert_eq!(c.tag_permission(s), Some(Permission::Disabled));

        // Reading through `r_mut` returns 99 cleanly.
        let (v3, _) = c.read_bytes(r_mut, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(v3.try_into().unwrap()), 99);
        c.free_heap(root, loc).unwrap();
    }

    #[test]
    fn tree_borrows_valid_mutable_reborrow_chain() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "reborrow_chain", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();

        // `&mut x` -> `&mut *r1` -> write via `r2` -> parent `r1` read & write -> root read.
        let r1 = c.retag_mut(root, Some(8), loc.clone()).unwrap();
        let r2 = c.retag_mut(r1, Some(8), loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r1), Some(Permission::Reserved { conflicted: false }));
        assert_eq!(c.tag_permission(r2), Some(Permission::Reserved { conflicted: false }));

        // Child write activates both `r2` and ancestor `r1`.
        c.write_bytes(r2, &111u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r2), Some(Permission::Active));
        assert_eq!(c.tag_permission(r1), Some(Permission::Active));

        // Parent read is foreign to `r2` (`Active -> Frozen`), valid for `r1`.
        let (b, _) = c.read_bytes(r1, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(b.try_into().unwrap()), 111);
        assert_eq!(c.tag_permission(r2), Some(Permission::Frozen));
        assert_eq!(c.tag_permission(r1), Some(Permission::Active));

        // Parent write is foreign to `r2` (`Frozen -> Disabled`), valid for `r1`.
        c.write_bytes(r1, &222u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r2), Some(Permission::Disabled));
        assert_eq!(c.tag_permission(r1), Some(Permission::Active));

        // Root read demotes `r1` to `Frozen`, reads 222 cleanly.
        let (b2, _) = c.read_bytes(root, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(b2.try_into().unwrap()), 222);
        assert_eq!(c.tag_permission(r1), Some(Permission::Frozen));

        // Later use of invalidated child `r2` is UB!
        let err = c.read_bytes(r2, 8, 8, AccessKind::Read, loc.clone()).unwrap_err();
        assert!(matches!(
            err,
            MiriError::AliasingViolation { permission: Permission::Disabled, .. }
        ));

        c.free_heap(root, loc).unwrap();
    }

    #[test]
    fn tree_borrows_valid_unsafe_cell_interior_mutability() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "unsafe_cell", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        c.write_bytes(root, &1u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();

        // Create `&UnsafeCell<T>` and two sibling `*mut T` raw pointers from it.
        let cell = c.retag_interior_mut(root, Some(8), loc.clone()).unwrap();
        assert!(cell.prov.unwrap().is_interior_mut);
        let p1 = c.retag_raw(cell, loc.clone()).unwrap();
        let p2 = c.retag_raw(cell, loc.clone()).unwrap();

        // Also create an unrelated frozen `&T` directly from `root`.
        let unrelated_shared = c.retag_shared(root, Some(8), loc.clone()).unwrap();

        // Alternating writes through sibling raw pointers derived from `UnsafeCell` are VALID!
        c.write_bytes(p1, &50u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        c.write_bytes(p2, &75u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        let (v1, _) = c.read_bytes(p1, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(v1.try_into().unwrap()), 75);
        c.write_bytes(p1, &88u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        let (v2, _) = c.read_bytes(p2, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(v2.try_into().unwrap()), 88);

        // Meanwhile, the unrelated `&T` (`Frozen`) WAS invalidated by the write!
        assert_eq!(c.tag_permission(unrelated_shared), Some(Permission::Disabled));
        let err = c.read_bytes(unrelated_shared, 8, 8, AccessKind::Read, loc.clone()).unwrap_err();
        assert!(matches!(
            err,
            MiriError::AliasingViolation { permission: Permission::Disabled, .. }
        ));

        c.free_heap(root, loc).unwrap();
    }

    #[test]
    fn tree_borrows_valid_unsafe_cell_bytecode_e2e() {
        // Cell(i64=10) -> Lend(uniq=2, &UnsafeCell<i64>) -> p1 = AddressOf(cell), p2 = AddressOf(cell)
        // -> write p1 = 30, write p2 = 70, read p1 -> 70!
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let prog = make_program(
            vec![
                // fn 0 (cell_user): var 0 is &UnsafeCell<i64>
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),       // var 1: PtrMut(p1)
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),               // var 2: p1
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),       // var 3: PtrMut(p2)
                    Instr::Op(Rhs::Place(Place { var: 3, path: vec![0] })),               // var 4: p2
                    Instr::Mem(MemOp::WriteBits, vec![Atom::Var(2), Atom::Int(64), Atom::Int(30)]),
                    Instr::Mem(MemOp::WriteBits, vec![Atom::Var(4), Atom::Int(64), Atom::Int(70)]),
                    Instr::Mem(MemOp::ReadBits, vec![Atom::Var(2), Atom::Int(64)]),       // var 7: 70
                    Instr::Ret(Atom::Var(7)),
                ],
                // fn 1 (owner): var 0 is cell root ref
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Lend { uniq: 2, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] },
                    Instr::Ret(Atom::Var(2)),
                ],
                // fn 2 (main)
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(10), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["cell_user", "owner", "main"],
            vec![],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "70");
        assert!(res.stats.total_retags >= 3);
    }

    #[test]
    fn tree_borrows_valid_split_borrow_disjoint_struct_fields() {
        // 16-byte struct { a: i64 @ 0..8, b: i64 @ 8..16 }:
        // FocusL field 0 + Lend(&mut) AND FocusL field 1 + Lend(&mut) simultaneously!
        let struct_lay = Rc::new(Lay::Fields(0, vec![(0, Lay::Int(8, true)), (8, Lay::Int(8, true))]));
        let laid = Rc::new(Laid { size: 16, align: 8, lay: (*struct_lay).clone() });
        let i64_lay = Rc::new(Lay::Int(8, true));

        let prog = make_program(
            vec![
                // fn 0 (inner): receives (ra: &mut i64, rb: &mut i64) both protected on disjoint ranges!
                vec![
                    Instr::Mem(MemOp::StoreL(Rc::clone(&i64_lay)), vec![Atom::Var(0), Atom::Int(100)]),
                    Instr::Mem(MemOp::StoreL(Rc::clone(&i64_lay)), vec![Atom::Var(1), Atom::Int(200)]),
                    Instr::Mem(MemOp::LoadL(Rc::clone(&i64_lay)), vec![Atom::Var(0)]), // var 4: 100
                    Instr::Mem(MemOp::LoadL(Rc::clone(&i64_lay)), vec![Atom::Var(1)]), // var 5: 200
                    Instr::Op(Rhs::Prim(Prim::Int(IntOp::Add, 64), vec![Atom::Var(4), Atom::Var(5)])),
                    Instr::Ret(Atom::Var(6)),
                ],
                // fn 1 (lend_b): receives (ra, rb_root) -> lends rb as &mut into fn 0
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Lend {
                        uniq: 1,
                        r: Atom::Var(1),
                        thunk: Atom::Var(2),
                        pre: vec![Atom::Var(0)],
                        post: vec![],
                    },
                    Instr::Ret(Atom::Var(3)),
                ],
                // fn 2 (owner): var 0 is struct ref -> FocusL(0), FocusL(1) -> Lend(uniq=1, field0) -> lend_b
                vec![
                    Instr::Mem(MemOp::FocusL(Rc::clone(&struct_lay)), vec![Atom::Var(0), Atom::Int(0)]), // var 1: &mut s.a
                    Instr::Mem(MemOp::FocusL(Rc::clone(&struct_lay)), vec![Atom::Var(0), Atom::Int(1)]), // var 2: &mut s.b
                    Instr::Op(Rhs::Closure(1, vec![])),                                                   // var 3: lend_b
                    Instr::Lend {
                        uniq: 1,
                        r: Atom::Var(1),
                        thunk: Atom::Var(3),
                        pre: vec![],
                        post: vec![Atom::Var(2)],
                    },
                    Instr::Ret(Atom::Var(4)),
                ],
                // fn 3 (main)
                vec![
                    Instr::Op(Rhs::Construct(0, vec![Atom::Int(1), Atom::Int(2)])),
                    Instr::Op(Rhs::Closure(2, vec![])),
                    Instr::Cell { init: Atom::Var(0), thunk: Atom::Var(1), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(2)),
                ],
            ],
            vec!["inner", "lend_b", "owner", "main"],
            vec![],
        );
        let res = run_prog(prog, true).unwrap();
        assert_eq!(res.value, "300");
    }

    #[test]
    fn tree_borrows_ub_aliasing_mut_refs_caught() {
        // Case A: r1 = &mut x, r2 = &mut x, write r1, write r2 -> AliasingViolation!
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "alias_mut", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();

        let r1 = c.retag_mut(root, Some(8), loc.clone()).unwrap();
        let r2 = c.retag_mut(root, Some(8), loc.clone()).unwrap();

        c.write_bytes(r1, &1u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r1), Some(Permission::Active));
        assert_eq!(c.tag_permission(r2), Some(Permission::Disabled));

        let err = c
            .write_bytes(r2, &2u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(
            err,
            MiriError::AliasingViolation {
                alloc_id: AllocId(1),
                access: AccessKind::Write,
                permission: Permission::Disabled,
                protected: false,
                ..
            }
        ));

        // Case B: sequential create r1 -> write r1 -> create r2 -> write r2 -> read/write r1 -> AliasingViolation!
        let r3 = c.retag_mut(root, Some(8), loc.clone()).unwrap();
        c.write_bytes(r3, &10u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        let r4 = c.retag_mut(root, Some(8), loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r3), Some(Permission::Frozen));
        c.write_bytes(r4, &20u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r3), Some(Permission::Disabled));

        let err_read = c.read_bytes(r3, 8, 8, AccessKind::Read, loc.clone()).unwrap_err();
        assert!(matches!(
            err_read,
            MiriError::AliasingViolation { access: AccessKind::Read, permission: Permission::Disabled, .. }
        ));
        let err_write = c
            .write_bytes(r3, &30u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(
            err_write,
            MiriError::AliasingViolation { access: AccessKind::Write, permission: Permission::Disabled, .. }
        ));
        c.free_heap(root, loc).unwrap();
    }

    #[test]
    fn tree_borrows_ub_aliasing_mut_refs_bytecode_e2e() {
        // Obtain two aliasing `&mut` refs via Lend(uniq=1, escape), write r1, write r2 -> AliasingViolation!
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let i64_lay = Rc::new(Lay::Int(8, true));
        let prog = make_program(
            vec![
                // fn 0 (escape): returns borrowed ref
                vec![Instr::Ret(Atom::Var(0))],
                // fn 1 (owner): var 0 is cell root ref
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),                                                   // var 1
                    Instr::Lend { uniq: 1, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] }, // var 2: r1 (&mut)
                    Instr::Lend { uniq: 1, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] }, // var 3: r2 (&mut)
                    Instr::Mem(MemOp::StoreL(Rc::clone(&i64_lay)), vec![Atom::Var(2), Atom::Int(11)]),    // write r1 -> r2 Disabled!
                    Instr::Mem(MemOp::StoreL(Rc::clone(&i64_lay)), vec![Atom::Var(3), Atom::Int(22)]),    // write r2 -> UB!
                    Instr::Mem(MemOp::LoadL(Rc::clone(&i64_lay)), vec![Atom::Var(2)]),
                    Instr::Ret(Atom::Var(6)),
                ],
                // fn 2 (main)
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(0), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["escape", "owner", "main"],
            vec![],
        );
        let err = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err,
            MiriError::AliasingViolation {
                access: AccessKind::Write,
                permission: Permission::Disabled,
                ..
            }
        ));
        assert!(err.to_string().contains("miri::aliasing-violation"));
    }

    #[test]
    fn tree_borrows_ub_write_through_shared_ref_cast_to_mut_ptr_caught() {
        // Direct checker API: &T cast to *mut T -> write -> WriteThroughSharedRef!
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "write_shared", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        let shared = c.retag_shared(root, Some(8), loc.clone()).unwrap();
        let raw_mut = c.retag_raw(shared, loc.clone()).unwrap();

        let err = c
            .write_bytes(raw_mut, &123u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(
            err,
            MiriError::WriteThroughSharedRef {
                alloc_id: AllocId(1),
                access: AccessKind::Write,
                ..
            }
        ));
        assert!(err.to_string().contains("miri::write-through-shared-ref"));
        c.free_heap(root, loc).unwrap();

        // Bytecode E2E: Lend(uniq=0, &T) -> AddressOf -> WriteBits -> WriteThroughSharedRef!
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let prog = make_program(
            vec![
                // fn 0 (bad_writer): var 0 is &i64 (Frozen)
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),       // var 1: *mut i64 derived from &i64
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),               // var 2: addr
                    Instr::Mem(MemOp::WriteBits, vec![Atom::Var(2), Atom::Int(64), Atom::Int(999)]), // UB!
                    Instr::Ret(Atom::Int(0)),
                ],
                // fn 1 (owner)
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Lend { uniq: 0, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] },
                    Instr::Ret(Atom::Var(2)),
                ],
                // fn 2 (main)
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(5), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["bad_writer", "owner", "main"],
            vec![],
        );
        let err2 = run_prog(prog, false).unwrap_err();
        assert!(matches!(err2, MiriError::WriteThroughSharedRef { access: AccessKind::Write, .. }));
    }

    #[test]
    fn tree_borrows_ub_raw_mutation_invalidates_live_shared_ref_caught() {
        // Mutate x through raw *mut T while shared r = &x is still live, then read *r -> AliasingViolation (Disabled)!
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "raw_invalidates_shared", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        let raw_p = c.retag_raw(root, loc.clone()).unwrap();
        let shared_r = c.retag_shared(root, Some(8), loc.clone()).unwrap();

        assert_eq!(c.tag_permission(shared_r), Some(Permission::Frozen));
        c.write_bytes(raw_p, &777u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(shared_r), Some(Permission::Disabled));

        let err = c.read_bytes(shared_r, 8, 8, AccessKind::Read, loc.clone()).unwrap_err();
        assert!(matches!(
            err,
            MiriError::AliasingViolation {
                access: AccessKind::Read,
                permission: Permission::Disabled,
                ..
            }
        ));
        c.free_heap(root, loc).unwrap();

        // Bytecode E2E: p = AddressOf(root), r = Lend(uniq=0, escape), WriteBits(p, 42), LoadL(r) -> AliasingViolation!
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let i64_lay = Rc::new(Lay::Int(8, true));
        let prog = make_program(
            vec![
                vec![Instr::Ret(Atom::Var(0))],
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),       // var 1: PtrMut
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),               // var 2: raw_p
                    Instr::Op(Rhs::Closure(0, vec![])),                                   // var 3: escape
                    Instr::Lend { uniq: 0, r: Atom::Var(0), thunk: Atom::Var(3), pre: vec![], post: vec![] }, // var 4: r (&i64)
                    Instr::Mem(MemOp::WriteBits, vec![Atom::Var(2), Atom::Int(64), Atom::Int(42)]), // disables r!
                    Instr::Mem(MemOp::LoadL(Rc::clone(&i64_lay)), vec![Atom::Var(4)]),    // UB: read Disabled r!
                    Instr::Ret(Atom::Var(6)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(1), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["escape", "owner", "main"],
            vec![],
        );
        let err2 = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err2,
            MiriError::AliasingViolation {
                access: AccessKind::Read,
                permission: Permission::Disabled,
                ..
            }
        ));
    }

    #[test]
    fn tree_borrows_ub_protector_foreign_write_and_read_during_call_caught() {
        // 1. Direct API: foreign write on protected `&mut` (even before child write) -> immediate protector UB!
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "protector_api", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        let raw = c.retag_raw(root, loc.clone()).unwrap();
        let arg_mut = c.retag_mut(root, Some(8), loc.clone()).unwrap();
        let prot_range = c.protect_tag(arg_mut, Some(8), &loc).unwrap();

        let err_fw = c
            .write_bytes(raw, &1u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(err_fw, MiriError::AliasingViolation { protected: true, .. }));

        // 2. Direct API: foreign read on protected `Reserved` marks `conflicted: true`;
        //    subsequent child write while still protected -> immediate protector UB!
        let _ = c.read_bytes(raw, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(arg_mut), Some(Permission::Reserved { conflicted: true }));
        let err_cw = c
            .write_bytes(arg_mut, &2u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(err_cw, MiriError::AliasingViolation { protected: true, .. }));

        // 3. Direct API: freeing allocation while protected tag is active -> immediate protector UB!
        let err_free = c.free_heap(root, loc.clone()).unwrap_err();
        assert!(matches!(err_free, MiriError::AliasingViolation { protected: true, access: AccessKind::Free, .. }));

        // Once protector ends, conflicted flag clears and `arg_mut` can write!
        c.unprotect_tag(arg_mut.prov.unwrap().alloc_id, arg_mut.prov.unwrap().tag, prot_range);
        assert_eq!(c.tag_permission(arg_mut), Some(Permission::Reserved { conflicted: false }));
        c.write_bytes(arg_mut, &3u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();

        // 4. Direct API: protected `Active` `&mut` + foreign read -> immediate protector UB!
        let prot2 = c.protect_tag(arg_mut, Some(8), &loc).unwrap();
        let err_fr = c.read_bytes(raw, 8, 8, AccessKind::Read, loc.clone()).unwrap_err();
        assert!(matches!(
            err_fr,
            MiriError::AliasingViolation { protected: true, permission: Permission::Active, .. }
        ));
        c.unprotect_tag(arg_mut.prov.unwrap().alloc_id, arg_mut.prov.unwrap().tag, prot2);
        c.free_heap(root, loc).unwrap();

        // 5. Bytecode E2E: callee receives protected `&mut` via `Lend(uniq=1)` AND raw ptr to same cell;
        //    writing through raw ptr during call triggers immediate protector UB even without ever using `&mut`!
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let prog = make_program(
            vec![
                // fn 0 (callee): var 0 is protected `&mut i64`, var 1 is captured raw `*mut i64`
                vec![
                    Instr::Mem(MemOp::WriteBits, vec![Atom::Var(1), Atom::Int(64), Atom::Int(55)]), // protector UB!
                    Instr::Ret(Atom::Int(0)),
                ],
                // fn 1 (owner): var 0 is cell root ref
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),       // var 1: PtrMut
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),               // var 2: raw_p
                    Instr::Op(Rhs::Closure(0, vec![Atom::Var(2)])),                       // var 3: callee capturing raw_p
                    Instr::Lend { uniq: 1, r: Atom::Var(0), thunk: Atom::Var(3), pre: vec![], post: vec![] },
                    Instr::Ret(Atom::Var(4)),
                ],
                // fn 2 (main)
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(9), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["callee", "owner", "main"],
            vec![],
        );
        let err_e2e = run_prog(prog, false).unwrap_err();
        assert!(matches!(
            err_e2e,
            MiriError::AliasingViolation {
                protected: true,
                access: AccessKind::Write,
                ..
            }
        ));
    }

    #[test]
    fn tree_borrows_ub_demoted_mut_ref_write_after_foreign_read_caught() {
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "demoted_mut", 1);
        let root = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        let r_mut = c.retag_mut(root, Some(8), loc.clone()).unwrap();

        c.write_bytes(r_mut, &10u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r_mut), Some(Permission::Active));

        // Foreign read demotes `r_mut` from `Active` to `Frozen`.
        let _ = c.read_bytes(root, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(c.tag_permission(r_mut), Some(Permission::Frozen));

        // Reading through `r_mut` is STILL allowed while `Frozen`!
        let (v, _) = c.read_bytes(r_mut, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        assert_eq!(u64::from_le_bytes(v.try_into().unwrap()), 10);

        // Writing through `r_mut` now is UB (`AliasingViolation`, demoted to Frozen)!
        let err = c
            .write_bytes(r_mut, &20u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(
            err,
            MiriError::AliasingViolation {
                access: AccessKind::Write,
                permission: Permission::Frozen,
                ..
            }
        ));
        c.free_heap(root, loc).unwrap();
    }

    #[test]
    fn tree_borrows_value_cell_aliasing_and_shared_write_caught() {
        // Non-laid-out value cell (`Instr::Cell { lay: None }`):
        // 1. Write through shared `&T` -> WriteThroughSharedRef
        let prog_shared = make_program(
            vec![
                vec![
                    Instr::Mem(MemOp::Store, vec![Atom::Var(0), Atom::Int(99)]),
                    Instr::Ret(Atom::Int(0)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Lend { uniq: 0, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] },
                    Instr::Ret(Atom::Var(2)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(1), thunk: Atom::Var(0), tail: false, lay: None },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["bad_store", "owner", "main"],
            vec![],
        );
        let err1 = run_prog(prog_shared, false).unwrap_err();
        assert!(matches!(err1, MiriError::WriteThroughSharedRef { access: AccessKind::Write, .. }));

        // 2. Aliasing `&mut` on value cell -> AliasingViolation
        let prog_alias = make_program(
            vec![
                vec![Instr::Ret(Atom::Var(0))],
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Lend { uniq: 1, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] },
                    Instr::Lend { uniq: 1, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] },
                    Instr::Mem(MemOp::Store, vec![Atom::Var(2), Atom::Int(5)]),
                    Instr::Mem(MemOp::Load, vec![Atom::Var(3)]),
                    Instr::Ret(Atom::Var(5)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(1), thunk: Atom::Var(0), tail: false, lay: None },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["escape", "owner", "main"],
            vec![],
        );
        let err2 = run_prog(prog_alias, false).unwrap_err();
        assert!(matches!(
            err2,
            MiriError::AliasingViolation { access: AccessKind::Read, permission: Permission::Disabled, .. }
        ));
    }

    #[test]
    fn tree_borrows_pointer_tag_roundtrips_through_memory() {
        // Storing a `&T`-derived raw pointer into memory and reloading it must preserve its TagId
        // so writing through the reloaded pointer still triggers WriteThroughSharedRef!
        let mut c = MiriChecker::default();
        let loc = Location::new(0, "tag_roundtrip", 1);
        let target = c.alloc_heap(8, 8, true, loc.clone()).unwrap();
        let slot = c.alloc_heap(8, 8, true, loc.clone()).unwrap();

        let shared = c.retag_shared(target, Some(8), loc.clone()).unwrap();
        let raw_from_shared = c.retag_raw(shared, loc.clone()).unwrap();

        c.write_bytes(
            slot,
            &raw_from_shared.addr.to_le_bytes(),
            8,
            raw_from_shared.prov,
            AccessKind::Write,
            loc.clone(),
        )
        .unwrap();

        let (bytes, reloaded_prov) = c.read_bytes(slot, 8, 8, AccessKind::Read, loc.clone()).unwrap();
        let reloaded = MiriPointer {
            addr: u64::from_le_bytes(bytes.try_into().unwrap()),
            prov: reloaded_prov,
        };
        assert_eq!(reloaded.prov, raw_from_shared.prov);

        let err = c
            .write_bytes(reloaded, &123u64.to_le_bytes(), 8, None, AccessKind::Write, loc.clone())
            .unwrap_err();
        assert!(matches!(err, MiriError::WriteThroughSharedRef { .. }));

        c.free_heap(slot, loc.clone()).unwrap();
        c.free_heap(target, loc).unwrap();
    }

    #[test]
    fn tree_borrows_opt_out_flag_disables_aliasing_checks() {
        let laid = Rc::new(Laid { size: 8, align: 8, lay: Lay::Int(8, true) });
        let prog = make_program(
            vec![
                vec![
                    Instr::Mem(MemOp::AddressOf, vec![Atom::Var(0), Atom::Int(0)]),
                    Instr::Op(Rhs::Place(Place { var: 1, path: vec![0] })),
                    Instr::Mem(MemOp::WriteBits, vec![Atom::Var(2), Atom::Int(64), Atom::Int(42)]),
                    Instr::Mem(MemOp::ReadBits, vec![Atom::Var(2), Atom::Int(64)]),
                    Instr::Ret(Atom::Var(4)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(0, vec![])),
                    Instr::Lend { uniq: 0, r: Atom::Var(0), thunk: Atom::Var(1), pre: vec![], post: vec![] },
                    Instr::Ret(Atom::Var(2)),
                ],
                vec![
                    Instr::Op(Rhs::Closure(1, vec![])),
                    Instr::Cell { init: Atom::Int(5), thunk: Atom::Var(0), tail: false, lay: Some(laid) },
                    Instr::Ret(Atom::Var(1)),
                ],
            ],
            vec!["bad_writer", "owner", "main"],
            vec![],
        );
        let bytes = image::write(&prog);
        // Enabled by default -> catches WriteThroughSharedRef
        assert!(matches!(
            run_miri(&bytes),
            Err(MiriError::WriteThroughSharedRef { .. })
        ));
        // Opt-out (`tree_borrows: false`) -> succeeds with value "42"
        let res = run_miri_with_config(
            &bytes,
            VecDeque::new(),
            MiriConfig { check_leaks: true, strict_pointer_offset: true, tree_borrows: false },
        )
        .unwrap();
        assert_eq!(res.value, "42");
    }
}
