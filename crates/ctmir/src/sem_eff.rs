//! MIR semantics of the whole program (trusted; docs/x86/mir.md): state, memory and outcomes. `sem_eff_ty` reads types
//! and layouts, `sem_eff_ev` evaluates places, operands and rvalues, `sem_eff_leaf` holds the calls without a body, and
//! `sem_eff_run` the step relation and `eff_run`.
//!
//! Memory is a sequence of objects: the dump's global allocations, the locals of the active frames, the heap. An
//! object's index is its identity and is never reused. A byte (`AB`) is uninitialised, or a value with the provenance it
//! was stored with. Values are byte strings at a type; a typed copy checks validity and clears padding.
//!
//! Every choice the language leaves open is a parameter (`EEnv`): the addresses of globals, functions, locals and heap
//! blocks, and the kernel's answers. A theorem about a run quantifies over it.
//!
//! **Undefined behaviour is an outcome** (`Er::Ub`), separate from a panic, from a construct without semantics (`Unsup`)
//! and from an environment that breaks its contract (`Env`).
#[allow(unused_imports)]
use crate::mir::{InstanceDef, Ty};
#[allow(unused_imports)]
use crate::sem_heap::BShape;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::{apart, HUSZ};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ outcomes

/// Why a run is undefined.
pub enum Uk {
    /// An access outside a live object that the pointer's provenance allows (null, dangling, freed, out of bounds); under
    /// `EEnv::strict`, also the following of a pointer to such memory.
    Pointer,
    /// A misaligned access.
    Align,
    /// A byte string that is no value of the type it is read at (uninitialised, a bad tag, an integer out of range).
    Invalid,
    /// An unchecked operation outside its domain, a division by zero, pointer arithmetic out of bounds.
    Arith,
    /// `Index` past the end.
    Index,
    /// `Unreachable`, a false `assume`, the return of a function of type `!`.
    Unreachable,
    /// A write to memory that is not writable.
    ReadOnly,
    /// A call whose arguments do not fit the callee.
    Abi,
    /// An allocator call with a layout or a pointer its contract forbids.
    Alloc,
    /// A system call `sys.rs` gives no meaning.
    Sys,
    /// Only under `EEnv::strict`: a read through a shared reference of bytes written since it was made, a write
    /// through one, or two `&mut` arguments that overlap.
    Alias,
    /// Only under `EEnv::strict`: a projection into a variant that is not the active one, or the use of a pointer made of
    /// one whose enum has changed its variant, or of a pointer whose object is gone (even for no bytes).
    Inactive,
}

/// Why an evaluation has no value.
pub enum Er { Ub(Uk), Unsup, Panic, Env }

// ------------------------------------------------------------------ bytes and pointers

/// What a pointer may access: an object, or a function to call. `since` is `Some(t)` for a pointer derived from a shared
/// reference made when `t` writes had happened; `gd` are the enums a pointer was projected through. Only `EEnv::strict`
/// reads either.
pub enum Prov { Obj { id: nat, since: Option<nat>, gd: Seq<Gd> }, Fun(InstanceDef) }

/// The enum of type `ty` at `off` in the pointer's object holds variant `k`.
pub struct Gd { pub off: nat, pub ty: Ty, pub k: nat }

/// A machine word that may be a pointer.
pub struct PV { pub addr: nat, pub prov: Option<Prov> }

/// An abstract byte.
pub enum AB { Un, By(u8, Option<Prov>) }

pub open spec fn blank(n: nat) -> Seq<AB> { Seq::new(n, |_i: int| AB::Un) }

/// `n` bytes of `v`, little-endian, with provenance `p` (`v` modulo `2^(8n)`).
pub open spec fn enc(v: nat, n: nat, p: Option<Prov>) -> Seq<AB>
    decreases n,
{
    if n == 0 { seq![] } else { seq![AB::By((v % 256) as u8, p)] + enc(v / 256, (n - 1) as nat, p) }
}

/// The little-endian value of initialised bytes.
pub open spec fn dec(bs: Seq<AB>) -> Option<nat>
    decreases bs.len(),
{
    if bs.len() == 0 { Some(0) } else {
        match (bs[0], dec(bs.drop_first())) { (AB::By(x, _), Some(r)) => Some(x as nat + 256 * r), _ => None }
    }
}

/// The provenance all bytes share; `None` if they differ (a pointer assembled from parts has none).
pub open spec fn prov_of(bs: Seq<AB>) -> Option<Prov> {
    if bs.len() > 0 && bs[0] is By && forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]) is By && bs[i]->By_1 == bs[0]->By_1 {
        bs[0]->By_1
    } else { None }
}

/// The word in 8 initialised bytes.
pub open spec fn dec_pv(bs: Seq<AB>) -> Option<PV> {
    if bs.len() != 8 { None } else { match dec(bs) { Some(a) => Some(PV { addr: a, prov: prov_of(bs) }), None => None } }
}

pub open spec fn enc_pv(p: PV) -> Seq<AB> { enc(p.addr, 8, p.prov) }

pub open spec fn word(n: nat) -> PV { PV { addr: n, prov: None } }

/// A pointer to object `id`, unrestricted.
pub open spec fn obj_pv(addr: nat, id: nat) -> PV { PV { addr, prov: Some(Prov::Obj { id, since: None, gd: seq![] }) } }

/// `src` laid over `dst` from `off`.
pub open spec fn over(dst: Seq<AB>, off: nat, src: Seq<AB>) -> Seq<AB> {
    Seq::new(dst.len(), |i: int| if off <= i < off + src.len() { src[i - off] } else { dst[i] })
}

pub open spec fn part(bs: Seq<AB>, off: nat, n: nat) -> Seq<AB> { if off + n <= bs.len() { bs.subrange(off as int, (off + n) as int) } else { blank(n) } }

// ------------------------------------------------------------------ memory

/// What an object is, for the allocator's calls: only a `Heap` object can be freed by one.
pub enum OKind { Global, Stack, Heap }

pub struct Obj { pub addr: nat, pub size: nat, pub align: nat, pub live: bool, pub kind: OKind, pub wr: bool, pub bytes: Seq<AB> }

/// A write that happened: `n` bytes of object `id` from `off`.
pub struct Wr { pub id: nat, pub off: nat, pub n: nat }

/// The objects; every write so far (read only by the checks of `EEnv::strict`); and every `mmap` so far, the length and the result. An area
/// that `mmap` grants is no object: the allocator takes it, and its blocks are the heap's objects.
pub struct Mem { pub objs: Seq<Obj>, pub log: Seq<Wr>, pub maps: Seq<(nat, nat)> }

pub open spec fn oshape(o: Obj) -> BShape { BShape { addr: o.addr, size: o.size, align: o.align, live: o.live } }

/// What a choice of address may depend on: every object's address, size, alignment and liveness.
pub open spec fn mshape(mem: Mem) -> Seq<BShape> { Seq::new(mem.objs.len(), |k: int| oshape(mem.objs[k])) }

/// `[a, a + n)` is non-null, aligned, in the address space and meets no live object.
pub open spec fn room(mem: Mem, a: nat, n: nat, al: nat) -> bool {
    &&& a > 0 && al > 0 && a % al == 0 && a + n <= HUSZ
    &&& forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live && mem.objs[q].size > 0 && n > 0
        ==> apart(a, n, mem.objs[q].addr, mem.objs[q].size)
}

/// A new live object at the address the environment chose; an address without room breaks the environment's contract.
pub open spec fn new_obj(mem: Mem, a: Option<nat>, n: nat, al: nat, kind: OKind, bytes: Seq<AB>) -> Result<(nat, Mem), Er> {
    match a {
        Some(a) => if room(mem, a, n, al) && bytes.len() == n {
            Ok((mem.objs.len(), Mem { objs: mem.objs.push(Obj { addr: a, size: n, align: al, live: true, kind, wr: true, bytes }), ..mem }))
        } else { Err(Er::Env) },
        None => Err(Er::Env),
    }
}

pub open spec fn kill(mem: Mem, id: nat) -> Mem {
    if id < mem.objs.len() { Mem { objs: mem.objs.update(id as int, Obj { live: false, ..mem.objs[id as int] }), ..mem } } else { mem }
}

pub open spec fn kill_all(mem: Mem, ids: Seq<nat>, n: nat) -> Mem
    decreases n,
{
    if n == 0 || n > ids.len() { mem } else { kill(kill_all(mem, ids, (n - 1) as nat), ids[n - 1]) }
}

/// `n > 0` bytes at `p` lie in one live object `p` may access: its index and the offset.
pub open spec fn target(mem: Mem, p: PV, n: nat) -> Option<(nat, nat)> {
    match p.prov {
        Some(Prov::Obj { id, .. }) => if id < mem.objs.len() {
            let o = mem.objs[id as int];
            if o.live && o.addr <= p.addr && p.addr + n <= o.addr + o.size && o.bytes.len() == o.size { Some((id, (p.addr - o.addr) as nat)) } else { None }
        } else { None },
        _ => None,
    }
}

pub open spec fn since_of(p: PV) -> Option<nat> { match p.prov { Some(Prov::Obj { since, .. }) => since, _ => None } }

/// None of the `n` bytes of object `id` from `off` was written at or after time `t`.
pub open spec fn unwritten(log: Seq<Wr>, t: nat, id: nat, off: nat, n: nat) -> bool {
    forall|k: int| t <= k < log.len() ==> (#[trigger] log[k]).id != id || apart(log[k].off, log[k].n, off, n)
}

/// The `n` bytes at `p`, aligned to `al`. Zero bytes can be read through any aligned pointer.
pub open spec fn load(strict: bool, mem: Mem, p: PV, n: nat, al: nat) -> Result<Seq<AB>, Er> {
    if al == 0 || p.addr % al != 0 { Err(Er::Ub(Uk::Align)) } else if n == 0 { Ok(seq![]) } else {
        match target(mem, p, n) {
            Some((id, off)) => if strict && (since_of(p) matches Some(t) && !unwritten(mem.log, t, id, off, n)) { Err(Er::Ub(Uk::Alias)) } else {
                Ok(mem.objs[id as int].bytes.subrange(off as int, (off + n) as int))
            },
            None => Err(Er::Ub(Uk::Pointer)),
        }
    }
}

pub open spec fn put_bytes(mem: Mem, id: nat, off: nat, bs: Seq<AB>) -> Mem {
    let o = mem.objs[id as int];
    Mem { objs: mem.objs.update(id as int, Obj { bytes: over(o.bytes, off, bs), ..o }), log: mem.log.push(Wr { id, off, n: bs.len() }), ..mem }
}

pub open spec fn store(strict: bool, mem: Mem, p: PV, bs: Seq<AB>, al: nat) -> Result<Mem, Er> {
    if al == 0 || p.addr % al != 0 { Err(Er::Ub(Uk::Align)) } else if bs.len() == 0 { Ok(mem) } else {
        match target(mem, p, bs.len()) {
            Some((id, off)) => if !mem.objs[id as int].wr { Err(Er::Ub(Uk::ReadOnly)) }
                else if strict && since_of(p) is Some { Err(Er::Ub(Uk::Alias)) }
                else { Ok(put_bytes(mem, id, off, bs)) },
            None => Err(Er::Ub(Uk::Pointer)),
        }
    }
}

/// `p` moved by `d` bytes, both ends in (or one past the end of) one live object it may access; moving by zero is free.
pub open spec fn shift(mem: Mem, p: PV, d: int) -> Result<PV, Er> {
    if d == 0 { Ok(p) } else {
        match target(mem, p, 0) {
            Some((id, off)) => if 0 <= off + d <= mem.objs[id as int].size { Ok(PV { addr: (p.addr + d) as nat, prov: p.prov }) } else { Err(Er::Ub(Uk::Arith)) },
            None => Err(Er::Ub(Uk::Pointer)),
        }
    }
}

// ------------------------------------------------------------------ the environment

/// What the program and the kernel exchange in a system call, free of addresses and registers (`x86::sys::IoCall`,
/// `IoRet`): the number, the scalar arguments and the bytes handed over; the result and the bytes delivered.
pub struct IoCall { pub nr: u64, pub args: Seq<u64>, pub sent: Seq<u8> }

pub struct IoRet { pub ret: u64, pub got: Seq<u8> }

pub type Io = Seq<(IoCall, IoRet)>;

/// An address for `n` bytes at alignment `al`, given the shape of memory; `None`: there is none.
pub type Place3 = spec_fn(Seq<BShape>, nat, nat) -> Option<nat>;

/// The choices a run depends on: the kernel's answer to a call after the exchanges so far, and to an `mmap` of a length after those so far; the address of a heap block
/// (`None` fails the allocation) and of a local; the address of the global in row `k` of `allocs`, and of a function; what
/// `compare_bytes` returns, as 32 bits, of which the language fixes only the sign (`cmp_res`).
/// `strict` adds the checks `Uk::Alias` and `Uk::Inactive`, and one of `Uk::Pointer`: it only turns outcomes into undefined ones
/// (`sem_eff_agree`), and `eff_run`'s claims are about runs without it.
/// `num`: what the bytes of a pointer are as numbers. A typed read may strip bytes of their provenance (`sem_eff_ev::stripped`): an integer read from the
/// bytes of a pointer, or a pointer from the bytes of two. `None`: it gives the bytes of the address, as Rust has it. `Some(f)`: it gives `f(mem, p)`, byte
/// for byte, for the read at `p` in the memory `mem`. In the executable the address is another number, so `x86::whole` leaves this to the placement,
/// as it does the addresses.
pub struct EEnv {
    pub io: spec_fn(Io, IoCall) -> IoRet,
    pub map: spec_fn(Seq<(nat, nat)>, nat) -> nat,
    pub heap: Place3,
    pub stack: Place3,
    pub glob: spec_fn(nat) -> nat,
    pub func: spec_fn(InstanceDef) -> nat,
    pub cmp: spec_fn(Seq<u8>, Seq<u8>) -> nat,
    pub strict: bool,
    pub num: Option<spec_fn(Mem, PV) -> Seq<u8>>,
}

// ------------------------------------------------------------------ configurations

/// An evaluated place: where it is, the metadata of an unsized one (a slice's length, a trait object's vtable), its type,
/// and the variant a downcast chose. `bad`: the last pointer followed to it was not aligned for the type it points to. Such a place may
/// be named, and a pointer to it made, but not read (Rust reference, "Behavior considered undefined": a load from "a place that is
/// ... based on a misaligned pointer"; `sem_eff_ev::get`). rustc tells LLVM so: a byte of a node is loaded with the node's alignment. A store
/// through one is undefined too, which is not said here: nothing needs it, and what is said is a hypothesis.
pub struct Pl { pub p: PV, pub meta: Option<PV>, pub ty: Ty, pub var: Option<nat>, pub bad: bool }

/// A value: a byte string at a type.
pub struct EV { pub ty: Ty, pub bs: Seq<AB> }

/// An activation of `insts[inst]`, about to run block `bb`: the object of each local; the `&mut` arguments it was given
/// (read only by `EEnv::strict`); where the result goes and the
/// caller's next block (`None`: the result is dropped; the call does not return).
pub struct EFr { pub inst: nat, pub bb: nat, pub locs: Seq<nat>, pub muts: Seq<Option<PV>>, pub dest: Option<Pl>, pub next: Option<nat> }

/// A configuration: memory, the active frames (the last one runs) and the exchanges so far.
pub struct Cfg { pub mem: Mem, pub stk: Seq<EFr>, pub io: Io }

/// How a run ends: the entry returned (its result's bytes and the final memory), `exit_group`, one of `Er`'s cases, or
/// the fuel ran out. Each keeps the exchanges made.
pub enum EOut { Ret(Seq<AB>, Mem, Io), Exit(Io), Stop(Er, Io), Fuel(Io) }

pub enum St { Go(Cfg), Halt(EOut) }

} // verus!
