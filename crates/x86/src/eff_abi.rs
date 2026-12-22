//! **Rows of functions with effects** (docs/x86/design.md §7.4): entry, exit and the claim, between `ctmir::sem_eff`'s memory and the machine's.
//! `eff_refines` is to a function below `rt_start` what `whole::main_refines` is to `rt_start`, and gives it (`eff_whole`).
//!
//! **An object has a place of its own in the machine** (`Lie::at`), which is not its MIR address. The two cannot be one number: a moved argument and a result
//! built in place lie where the caller's object does, and MIR has both alive; a constant may lie at several addresses; most locals lie nowhere.
//! The two agree modulo a page, so code that tests an alignment does the same on both sides.
//!
//! **A function sees part of the memory**: the objects its arguments lead to. The others it leaves alone, in the machine (`may`) and in MIR (`unseen`); the
//! caller knows what they hold.
//!
//! **What no row can say**: that LLVM passes a field instead of the reference to its struct, or an address as an integer (MIR's is another; `rt_sys6` takes
//! some, and a call of it is an event and no row); a part of a pointer by itself; a heap block whose allocation LLVM removed and that is never freed; two
//! copies of a constant at different offsets in a page.
#[cfg(verus_keep_ghost)]
use crate::abi::{off_image, stack_ok, sysv_ret};
use crate::abi::{Layout, World};
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{heap_ok, own, view};
#[cfg(verus_keep_ghost)]
use crate::eff::{io_in, io_of};
use crate::eff::{Io, MirEnv};
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::refine::{prefix, run_at};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, mapped, state_ok, wrap, writable};
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
use crate::step::{End, Env};
#[cfg(verus_keep_ghost)]
use crate::whole::{answers, dying, env_of, mem_apart};
use crate::whole::{MachIo, Places};
use ctmir::mir::{Body, InstanceDef, MirCrate, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{layout, rigid};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::dec_pv;
use ctmir::sem_eff::{EEnv, EOut, Er, Mem, OKind, Obj, Prov, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::glob_obj;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::cmp_bs;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::eff_run;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_same::{agree, reach};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys::page_up;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{prim, szal};
#[cfg(verus_keep_ghost)]
use heap::model::*;
use vstd::prelude::*;

verus! {

/// How the caller passes a parameter. LLVM changes this for a function whose callers it sees all of.
pub enum Pass {
    /// As the ABI says. A copy in memory is the callee's own, to write too.
    Own,
    /// The callee only reads the copy, so it may be a constant in the image, and the caller may hand it on again.
    Read,
    /// The same, and it may be part of an object that another argument leads to.
    Shared,
    /// Not set: the callee does not use it.
    Unset,
}

/// `insts[inst]`'s code is at symbol value `sym`. From the arguments and the memory they lead to, `need` says what a call takes, its callees' calls included:
/// how many stack bytes below its return address, and how many bytes of MIR's address space for locals (`low`). It is no constant, for a recursive function
/// takes more for a deeper tree. `pass` has the parameters that are not `Own`; `gives`: the caller gets the result (LLVM drops one that nobody reads).
pub ghost struct EffRow { pub inst: usize, pub sym: u64, pub need: spec_fn(Seq<EV>, Mem) -> (nat, nat), pub pass: Seq<Pass>, pub gives: bool }

pub open spec fn passed(r: EffRow, k: int) -> Pass { if 0 <= k < r.pass.len() { r.pass[k] } else { Pass::Own } }

// ---- where things are ----

/// The same for the whole run: the address of the allocator's records; the addresses at which the image has read-only global `k`; the
/// addresses that stand for a function. What is at the last is for the table of rows to say.
pub struct Known { pub recs: u64, pub copy: ISet<(nat, nat)>, pub code: ISet<(InstanceDef, nat)> }

/// Where the machine has the objects: `at` of those that are seen; and of every heap block, seen or not, the allocator's block (`None`: the compiler
/// removed the allocation). `heap`: the allocator is set up.
pub struct Lie { pub at: spec_fn(nat) -> Option<nat>, pub block: spec_fn(nat) -> Option<u64>, pub heap: bool }

/// A global that nothing writes.
pub open spec fn frozen(mem: Mem, k: nat) -> bool { k < mem.objs.len() && mem.objs[k as int].kind is Global && !mem.objs[k as int].wr }

/// Object `k` is seen, and alive.
pub open spec fn seen(mem: Mem, l: Lie, k: nat) -> bool { (l.at)(k) is Some && k < mem.objs.len() && mem.objs[k as int].live }

pub open spec fn cls(o: Obj) -> int { cls_of(o.size as u64, o.align as u64) }

/// The bytes that are object `k`'s alone: of a heap block all that the allocator gave.
pub open spec fn extent(mem: Mem, l: Lie, k: nat) -> (int, int) {
    let o = mem.objs[k as int];
    ((l.at)(k)->Some_0 as int, if o.kind is Heap { blk(cls(o)) as int } else { o.size as int })
}

pub open spec fn within(r: (int, int), x: int) -> bool { r.0 <= x < r.0 + r.1 }

pub open spec fn off(r: (int, int), q: (int, int)) -> bool { disjoint(r.0, r.1, q.0, q.1) }

// ---- bytes ----

/// The machine's word `x` stands for the pointer `p`. A pointer to a dead object may be any word; one to an object that lives and is not seen is not allowed.
pub open spec fn ptr_rep(kn: Known, mem: Mem, l: Lie, p: PV, x: nat) -> bool {
    match p.prov {
        None => x == p.addr,
        Some(Prov::Fun(i)) => kn.code.contains((i, x)),
        Some(Prov::Obj { id, .. }) => id < mem.objs.len() && {
            let o = mem.objs[id as int];
            if frozen(mem, id) { exists|a: nat| #[trigger] kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr) }
            else { o.live ==> (l.at)(id) is Some && x == wrap((l.at)(id)->Some_0 + p.addr - o.addr) }
        },
    }
}

/// The pointer that the aligned word around byte `i` holds whole.
pub open spec fn word_at(bs: Seq<AB>, i: int) -> Option<PV> {
    let j = i - i % 8;
    if 0 <= j && j + 8 <= bs.len() { match dec_pv(bs.subrange(j, j + 8)) { Some(p) => if p.prov is Some { Some(p) } else { None }, None => None } } else { None }
}

/// Byte `i` of `bs` is what `rd` reads there: any byte for an uninitialised one; a pointer counts by the word. Of a part of a pointer nothing is
/// known, so a row that hands one on is not accepted.
pub open spec fn byte_rep(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, i: int, rd: spec_fn(int) -> u8) -> bool {
    match bs[i] {
        AB::Un => true,
        AB::By(v, None) => rd(i) == v,
        AB::By(_, Some(_)) => word_at(bs, i) matches Some(p) && ptr_rep(kn, mem, l, p, rd_le(rd, i - i % 8, 8)),
    }
}

pub open spec fn bytes_rep(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, rd: spec_fn(int) -> u8) -> bool {
    forall|i: int| 0 <= i < bs.len() ==> #[trigger] byte_rep(kn, mem, l, bs, i, rd)
}

/// `n` mapped bytes at `a`, not null and without a wrap.
pub open spec fn there(s: MState, a: int, n: int) -> bool { 0 < a && a + n <= u64::MAX && mapped(s, a as u64, n as nat) }

/// `o` lies at `a`.
pub open spec fn obj_rep(kn: Known, mem: Mem, l: Lie, o: Obj, a: nat, s: MState) -> bool {
    &&& a % 4096 == o.addr % 4096
    &&& there(s, a as int, o.size as int)
    &&& bytes_rep(kn, mem, l, o.bytes, mem_rd(s.mem, a as int))
}

// ---- the allocator ----

/// The allocator may write byte `x`: its own, or one of an area and of no block handed out.
pub open spec fn loose(s: MState, hp: u64, x: int) -> bool {
    own(s, hp, x) || exists|b: int| 0 <= b < 64 && (#[trigger] view(s, hp)[b]).lo <= x < view(s, hp)[b].end && !in_block(view(s, hp), b, x)
}

/// `x` is in a live block of class `b`.
pub open spec fn in_block(h: HeapV, b: int, x: int) -> bool { exists|a: u64| #[trigger] live(h, b, a) && a <= x < a + blk(b) }

pub open spec fn tight(s: MState, l: Lie, hp: u64, r: (int, int)) -> bool { l.heap ==> forall|x: int| #[trigger] within(r, x) ==> !loose(s, hp, x) }

/// MIR's address space: heap blocks from here up, `2^41` bytes for each class; everything else below.
pub open spec fn heap_base() -> int { 0x4000_0000_0000_0000 }

/// The MIR address of block `a` of class `b`: its place in the area, so blocks lie apart as they do in the machine, and no order of requests leaves a new one
/// without an address. It is `a` modulo `2^40`, so aligned as `a` is.
pub open spec fn mir_at(h: HeapV, b: int, a: u64) -> int { heap_base() + b * 0x200_0000_0000 + h[b].lo as int % 0x100_0000_0000 + (a - h[b].lo) }

/// Object `k` is a live heap block that the allocator has too.
pub open spec fn is_block(mem: Mem, l: Lie, k: nat) -> bool { k < mem.objs.len() && mem.objs[k as int].live && mem.objs[k as int].kind is Heap && (l.block)(k) is Some }

/// Such an object is a live block of the allocator, no two the same. An area has at most `2^40` bytes (`rt::alloc::init` asks for `2^36`).
pub open spec fn housed(mem: Mem, l: Lie, s: MState, hp: u64) -> bool {
    let h = view(s, hp);
    &&& heap_ok(s, hp)
    &&& forall|b: int| 0 <= b < 64 ==> (#[trigger] h[b]).end - h[b].lo <= 0x100_0000_0000
    &&& forall|k: nat| #[trigger] is_block(mem, l, k) ==> {
        let (o, a) = (mem.objs[k as int], (l.block)(k)->Some_0);
        1 <= o.size <= u64::MAX && 1 <= o.align <= u64::MAX && live(h, cls(o), a) && o.addr == mir_at(h, cls(o), a)
    }
    &&& forall|j: nat, k: nat| #[trigger] is_block(mem, l, j) && #[trigger] is_block(mem, l, k) && j != k ==> (l.block)(j) != (l.block)(k)
}

/// Every other live object ends at `top` or below: from there on MIR's address space is free for the locals of a call.
pub open spec fn low(mem: Mem, l: Lie, top: int) -> bool {
    forall|k: nat| k < mem.objs.len() && (#[trigger] mem.objs[k as int]).live && !is_block(mem, l, k) ==> mem.objs[k as int].addr + mem.objs[k as int].size <= top
}

// ---- memory ----

/// The machine in `s` has the memory `mem`, as far as it is seen.
pub open spec fn mem_rep(kn: Known, mem: Mem, l: Lie, s: MState) -> bool {
    &&& forall|k: nat| (#[trigger] (l.at)(k)) is Some ==> k < mem.objs.len() && !frozen(mem, k)
    &&& forall|k: nat| #[trigger] seen(mem, l, k) ==> {
        let (o, a) = (mem.objs[k as int], (l.at)(k)->Some_0);
        &&& obj_rep(kn, mem, l, o, a, s)
        &&& o.wr ==> writable(s, a as u64, o.size)
        &&& if o.kind is Heap { l.heap && (l.block)(k) == Some(a as u64) } else { tight(s, l, kn.recs, extent(mem, l, k)) }
    }
    &&& forall|j: nat, k: nat| #[trigger] seen(mem, l, j) && #[trigger] seen(mem, l, k) && j != k ==> off(extent(mem, l, j), extent(mem, l, k))
    &&& forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) ==> frozen(mem, k) && mem.objs[k as int].live && obj_rep(kn, mem, l, mem.objs[k as int], a, s)
        && forall|i: int| 0 <= i < mem.objs[k as int].size ==> !s.wr.contains(#[trigger] wrap(a + i))
    &&& forall|k: int| 0 <= k < mem.maps.len() && !ctmir::sem_eff_sys::is_err((#[trigger] mem.maps[k]).1) ==> mapped(s, mem.maps[k].1 as u64, page_up(mem.maps[k].0))
    &&& l.heap ==> housed(mem, l, s, kn.recs)
}

/// The memory of a run: objects apart, whole, the globals where `e` has them, a read-only one as it began.
pub open spec fn mem_good(m: MirCrate, e: EEnv, mem: Mem) -> bool {
    &&& mem_apart(mem)
    &&& forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem.objs[k]).bytes.len() == mem.objs[k].size
    &&& m.allocs@.len() <= mem.objs.len()
    &&& forall|k: int| 0 <= k < m.allocs@.len() ==> {
        let (o, g) = (#[trigger] mem.objs[k], glob_obj(m, e, k as nat));
        o == Obj { bytes: o.bytes, ..g } && (!g.wr ==> o == g)
    }
}

/// `e` is an environment: `compare_bytes` gives the sign of the comparison, a function's address is one.
pub open spec fn env_good(e: EEnv) -> bool {
    &&& forall|x: Seq<u8>, y: Seq<u8>| {
        let (c, s) = (#[trigger] (e.cmp)(x, y), cmp_bs(x, y, 0));
        c < 0x1_0000_0000 && (c == 0 <==> s == 0) && (c >= 0x8000_0000 <==> s < 0)
    }
    &&& forall|i: InstanceDef| 0 < #[trigger] (e.func)(i) <= u64::MAX
}

// ---- how arguments and results are passed ----

/// `abi_pass::pass_mode` from the layout alone, which every type of a static dump has: raw pointers, `Box` and function pointers too.
pub open spec fn emode(m: MirCrate, t: Ty) -> Option<Mode> {
    match (szal(m, t), rigid(m, t), layout(m, t)) {
        (Some((z, _)), Some(r), Some(l)) => if z == 0 { Some(Mode::Ignore) } else if prim(m, t) is Some { scalar_mode(z) }
            else if r is Array { Some(if z <= 8 { Mode::One(z) } else { Mode::Indirect }) } else { abi_mode(l.abi, z) },
        _ => None,
    }
}

/// `abi_pass::ret_mode`.
pub open spec fn eret(m: MirCrate, t: Ty) -> Option<Mode> {
    if szal(m, t) matches Some((z, _)) && z > 16 && !is_vector(m, t) { Some(Mode::Indirect) } else if rigid(m, t) == Some(RigidTy::Never) { Some(Mode::Ignore) } else { emode(m, t) }
}

/// Registers and stack bytes used before parameter `j` (`abi_pass::cursor`).
pub open spec fn ecur(m: MirCrate, b: Body, j: nat) -> (nat, nat)
    decreases j,
{
    if j == 0 { (if eret(m, b.locals@[0].ty) == Some(Mode::Indirect) { 1nat } else { 0nat }, 0) } else {
        let (r, st) = ecur(m, b, (j - 1) as nat);
        let x = place(emode(m, b.locals@[j as int].ty)->Some_0, r, st);
        (x.1, x.2)
    }
}

/// The two words of parameter `j`; 0 where it has fewer.
pub open spec fn ewords(m: MirCrate, b: Body, j: nat, s: MState) -> (u64, u64) {
    let (r, st) = ecur(m, b, j);
    let at = place(emode(m, b.locals@[j + 1int].ty)->Some_0, r, st).0;
    (if at.len() > 0 { word(s, at[0]) } else { 0 }, if at.len() > 1 { word(s, at[1]) } else { 0 })
}

/// Region `k` the call hands over: the copy of an indirect parameter, or (`k == arg_count`) the area for the result.
pub open spec fn lent(m: MirCrate, r: EffRow, b: Body, k: int, s: MState) -> Option<(int, int)> {
    if 0 <= k < b.arg_count {
        let t = b.locals@[k + 1].ty;
        if emode(m, t) == Some(Mode::Indirect) && !(passed(r, k) is Unset) { Some((ewords(m, b, k as nat, s).0 as int, szal(m, t)->Some_0.0 as int)) } else { None }
    } else if k == b.arg_count && eret(m, b.locals@[0].ty) == Some(Mode::Indirect) { Some((s.gpr[7] as int, szal(m, b.locals@[0].ty)->Some_0.0 as int)) } else { None }
}

// ---- entry ----

/// A call: the machine's side, and MIR's with where its objects are.
pub struct ECall { pub e: Env, pub lay: Layout, pub s: MState, pub mem: Mem, pub io: ctmir::sem_eff::Io, pub vs: Seq<EV>, pub l: Lie, pub pl: Places, pub top: nat }

/// The stack the callee may use, the return address, and its arguments on the stack.
pub open spec fn frame(m: MirCrate, b: Body, x: ECall) -> (int, int) { (x.lay.rsp - x.lay.stk, (x.lay.stk + 8 + ecur(m, b, b.arg_count as nat).1) as int) }

pub open spec fn arg_in(w: World, kn: Known, r: EffRow, b: Body, x: ECall, j: nat) -> bool {
    let (t, v) = (b.locals@[j + 1int].ty, x.vs[j as int]);
    let (w0, w1) = ewords(w.m, b, j, x.s);
    let md = emode(w.m, t)->Some_0;
    &&& v.ty == t && (szal(w.m, t) matches Some((z, _)) && v.bs.len() == z)
    &&& passed(r, j as int) is Unset
        || bytes_rep(kn, x.mem, x.l, v.bs, if md == Mode::Indirect { mem_rd(x.s.mem, w0 as int) } else { value_rd(md, w0, w1) }) && extended(w.m, t, w0, w1)
}

/// Region `k` is aligned and off the stack; the callee's to write, it is off the image, the other regions and every object that is seen.
pub open spec fn lent_ok(w: World, kn: Known, r: EffRow, b: Body, x: ECall, k: int) -> bool {
    lent(w.m, r, b, k, x.s) matches Some(q) ==> {
        let how = lent_as(r, b, k);
        &&& szal(w.m, b.locals@[if k == b.arg_count { 0 } else { k + 1 }].ty) matches Some((_, al)) && q.0 % al as int == 0
        &&& there(x.s, q.0, q.1) && off(q, frame(w.m, b, x)) && tight(x.s, x.l, kn.recs, q)
        &&& how is Own ==> writable(x.s, q.0 as u64, q.1 as nat) && off_image(w.img, x.lay.base, q.0, q.1)
        &&& forall|j: int| 0 <= j <= b.arg_count && j != k && (#[trigger] lent(w.m, r, b, j, x.s)) is Some && (how is Own || lent_as(r, b, j) is Own)
            ==> off(q, lent(w.m, r, b, j, x.s)->Some_0)
        &&& !(how is Shared) ==> forall|i: nat| #[trigger] seen(x.mem, x.l, i) ==> off(q, extent(x.mem, x.l, i))
    }
}

/// The area for the result is always the callee's.
pub open spec fn lent_as(r: EffRow, b: Body, k: int) -> Pass { if k == b.arg_count { Pass::Own } else { passed(r, k) } }

/// `x` is a call of row `r`.
pub open spec fn eff_in(w: World, kn: Known, r: EffRow, x: ECall) -> bool {
    r.inst < w.m.insts@.len() && (w.m.insts@[r.inst as int].body matches Some(b) && {
        let s = x.s;
        // the signature
        &&& b.spread_arg is None && b.arg_count < b.locals@.len() && x.vs.len() == b.arg_count
        &&& eret(w.m, b.locals@[0].ty) is Some
        &&& forall|j: int| 0 <= j < b.arg_count ==> emode(w.m, (#[trigger] b.locals@[j + 1]).ty) is Some
        // the machine
        &&& env_ok(x.e) && state_ok(s) && loaded(w.img, x.lay.base, s) && !s.df
        &&& s.rip == wrap(x.lay.base + r.sym) && x.lay.rsp == s.gpr[4] && x.lay.ret == le_bytes(s.mem, s.gpr[4], 8)
        &&& (r.need)(x.vs, x.mem).0 <= x.lay.stk && stack_ok(w.img, x.lay, ecur(w.m, b, b.arg_count as nat).1, s)
        &&& tight(s, x.l, kn.recs, frame(w.m, b, x))
        // MIR's memory, and the two together
        &&& env_good(env_of(|_h, _c| arbitrary(), x.pl)) && mem_good(w.m, env_of(|_h, _c| arbitrary(), x.pl), x.mem)
        &&& mem_rep(kn, x.mem, x.l, s)
        &&& low(x.mem, x.l, x.top as int) && x.top + (r.need)(x.vs, x.mem).1 <= heap_base()
        &&& forall|k: nat| #[trigger] seen(x.mem, x.l, k) ==> off(extent(x.mem, x.l, k), frame(w.m, b, x))
        // what is passed
        &&& forall|j: nat| j < b.arg_count ==> #[trigger] arg_in(w, kn, r, b, x, j)
        &&& forall|k: int| 0 <= k <= b.arg_count ==> #[trigger] lent_ok(w, kn, r, b, x, k)
    })
}

// ---- exit ----

/// The callee may write the byte `a`, which was mapped: its stack, what was handed over as its own, an object that is seen and writable, and with an allocator what is `loose`.
pub open spec fn may(w: World, kn: Known, r: EffRow, b: Body, x: ECall, a: int) -> bool {
    ||| within(frame(w.m, b, x), a)
    ||| exists|k: int| 0 <= k <= b.arg_count && (#[trigger] lent(w.m, r, b, k, x.s)) is Some && lent_as(r, b, k) is Own && within(lent(w.m, r, b, k, x.s)->Some_0, a)
    ||| exists|k: nat| #[trigger] seen(x.mem, x.l, k) && x.mem.objs[k as int].wr && within(extent(x.mem, x.l, k), a)
    ||| x.l.heap && loose(x.s, kn.recs, a)
}

/// Room for a new object: not mapped before, or the allocator's to give, now or once a block that is seen is freed.
pub open spec fn was_free(kn: Known, x: ECall, a: int) -> bool {
    ||| !x.s.mem.dom().contains(a as u64)
    ||| x.l.heap && loose(x.s, kn.recs, a)
    ||| exists|k: nat| #[trigger] seen(x.mem, x.l, k) && x.mem.objs[k as int].kind is Heap && within(extent(x.mem, x.l, k), a)
}

/// The allocator across the call. A block that the callee does not see stays live. A callee that sets the allocator up takes the records, which were an object, and
/// memory that was not mapped.
pub open spec fn heap_out(kn: Known, x: ECall, l2: Lie, s2: MState) -> bool {
    let (h, h2) = (view(x.s, kn.recs), view(s2, kn.recs));
    if x.l.heap {
        &&& l2.heap && same_areas(h, h2)
        &&& forall|a: int| #[trigger] own(s2, kn.recs, a) == own(x.s, kn.recs, a)
        &&& forall|b: int, a: u64| #[trigger] live(h, b, a) ==> live(h2, b, a) || exists|k: nat| #[trigger] seen(x.mem, x.l, k) && x.mem.objs[k as int].kind is Heap && (x.l.at)(k) == Some(a as nat)
    } else {
        l2.heap ==> forall|a: int| #[trigger] loose(s2, kn.recs, a) ==> !x.s.mem.dom().contains(a as u64) || kn.recs <= a < kn.recs + 4096
    }
}

/// Objects are where they were. The callee may lose sight of the allocator's records, no other; what it adds is on the heap, in memory that was free.
pub open spec fn lie_out(kn: Known, x: ECall, mem2: Mem, l2: Lie) -> bool {
    let n = x.mem.objs.len();
    &&& forall|k: nat| k < n && mem2.objs[k as int].live ==> #[trigger] (l2.block)(k) == (x.l.block)(k)
    &&& forall|k: nat| k < n && mem2.objs[k as int].live ==> #[trigger] (l2.at)(k) == (x.l.at)(k) || (!x.l.heap && l2.heap && (l2.at)(k) is None && (x.l.at)(k) == Some(kn.recs as nat))
    &&& forall|k: nat| n <= k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live ==> mem2.objs[k as int].kind is Heap && (l2.block)(k) is Some
    &&& forall|k: nat, a: int| n <= k && #[trigger] seen(mem2, l2, k) && #[trigger] within(extent(mem2, l2, k), a) ==> was_free(kn, x, a)
}

/// The result's bytes, in rax and rdx or in the area whose address is returned in rax.
pub open spec fn ret_out(w: World, kn: Known, b: Body, x: ECall, bs: Seq<AB>, mem2: Mem, l2: Lie, s2: MState) -> bool {
    eret(w.m, b.locals@[0].ty) matches Some(md) && bytes_rep(kn, mem2, l2, bs, if md == Mode::Indirect { mem_rd(s2.mem, x.s.gpr[7] as int) } else { value_rd(md, s2.gpr[0], s2.gpr[2]) })
        && (md == Mode::Indirect ==> s2.gpr[0] == x.s.gpr[7])
}

/// An object that lives and that the callee did not see is as it was. This is no matter of course: a system call takes an address as a number, which may be
/// any object's. What else the caller asks of `mem2`, its objects' places among it, `ctmir::sem_eff_keep::thm_keep` says of every run.
pub open spec fn unseen(x: ECall, mem2: Mem) -> bool {
    forall|k: nat| k < x.mem.objs.len() && x.mem.objs[k as int].live && !#[trigger] seen(x.mem, x.l, k) ==> k < mem2.objs.len() && mem2.objs[k as int] == x.mem.objs[k as int]
}

/// `s2` is a return from the call `x`, whose MIR run returned `bs` in `mem2`.
pub open spec fn eff_out(w: World, kn: Known, r: EffRow, x: ECall, bs: Seq<AB>, mem2: Mem, l2: Lie, s2: MState) -> bool {
    w.m.insts@[r.inst as int].body matches Some(b) && {
        &&& state_ok(s2) && sysv_ret(x.s, s2)
        &&& forall|a: u64| #[trigger] x.s.mem.dom().contains(a) ==> s2.mem.dom().contains(a) && s2.wr.contains(a) == x.s.wr.contains(a) && (!may(w, kn, r, b, x, a as int) ==> s2.mem[a] == x.s.mem[a])
        &&& mem_rep(kn, mem2, l2, s2) && unseen(x, mem2)
        &&& lie_out(kn, x, mem2, l2) && heap_out(kn, x, l2, s2)
        &&& r.gives ==> ret_out(w, kn, b, x, bs, mem2, l2, s2)
    }
}

// ---- the claim ----

/// The exchanges up to step `n` of the machine's run of the call, those before the call included.
pub open spec fn call_io(w: World, x: ECall) -> MachIo { |n: nat| io_in(x.io) + io_of(run_at(w, x.e, x.lay, x.s, n).calls) }

pub open spec fn call_out(w: World, r: EffRow, x: ECall, me: MirEnv, pl: Places, fuel: nat) -> EOut { eff_run(w.m, env_of(me, pl), r.inst as nat, x.vs, x.mem, x.io, fuel) }

/// After `n` steps the machine has returned from what the MIR run `o` returned from, with the same exchanges.
pub open spec fn both_back(w: World, kn: Known, r: EffRow, x: ECall, n: nat, o: EOut) -> bool {
    &&& o matches EOut::Ret(bs, mem2, io) && io_in(io) == call_io(w, x)(n)
        && (run_at(w, x.e, x.lay, x.s, n).end matches End::Returned(s2) && exists|l2: Lie| #[trigger] eff_out(w, kn, r, x, bs, mem2, l2, s2))
}

/// The machine, `n` steps on, is in a run whose MIR ends as `o`: if it has returned, so has MIR; else its exchanges are among MIR's. After a panic of MIR's
/// the machine writes to stderr and exits (`whole::dying`), and does not return.
pub open spec fn follows(w: World, kn: Known, r: EffRow, x: ECall, n: nat, o: EOut) -> bool {
    let io = call_io(w, x)(n);
    if o matches EOut::Stop(Er::Ub(_), _) { true } else if run_at(w, x.e, x.lay, x.s, n).end is Returned { both_back(w, kn, r, x, n, o) } else {
        match o {
            EOut::Ret(_, _, q) | EOut::Exit(q) | EOut::Fuel(q) => prefix(io, io_in(q)),
            EOut::Stop(Er::Panic, q) => prefix(io, io_in(q)) || prefix(io_in(q), io) && dying(io.skip(q.len() as int)),
            EOut::Stop(_, _) => false,
        }
    }
}

/// The machine comes to where the MIR run `o` is.
pub open spec fn comes(w: World, kn: Known, r: EffRow, x: ECall, o: EOut) -> bool {
    match o {
        EOut::Ret(_, _, _) => exists|n: nat| #[trigger] both_back(w, kn, r, x, n, o),
        EOut::Exit(q) | EOut::Fuel(q) | EOut::Stop(Er::Panic, q) => exists|n: nat| prefix(io_in(q), #[trigger] call_io(w, x)(n)),
        EOut::Stop(Er::Ub(_), _) => true,
        EOut::Stop(_, _) => false,
    }
}

/// Enough steps of MIR account for the machine's `n`.
pub open spec fn caught_up(w: World, kn: Known, r: EffRow, x: ECall, me: MirEnv, pl: Places, n: nat) -> bool {
    exists|fuel: nat| follows(w, kn, r, x, n, #[trigger] call_out(w, r, x, me, pl, fuel))
}

/// With its new objects as `pl` says, the call's MIR body and the machine do the same. What was asked before the call keeps its answer.
pub open spec fn eff_fits(w: World, kn: Known, r: EffRow, x: ECall, me: MirEnv, pl: Places) -> bool {
    &&& agree(reach(x.mem), env_of(me, x.pl), env_of(me, pl))
    &&& forall|n: nat| #[trigger] caught_up(w, kn, r, x, me, pl, n)
    &&& forall|fuel: nat| comes(w, kn, r, x, #[trigger] call_out(w, r, x, me, pl, fuel))
}

/// **Refinement by a function with effects**: from every call, the code at `r.sym` and the MIR body `insts[r.inst]` make the same exchanges, and return together, in
/// states that `eff_out` relates, or not at all. Nothing is claimed after undefined behaviour of the MIR.
pub open spec fn eff_refines(w: World, kn: Known, r: EffRow) -> bool {
    forall|x: ECall, me: MirEnv| #[trigger] eff_in(w, kn, r, x) && #[trigger] answers(call_io(w, x), me) ==> exists|pl: Places| #[trigger] eff_fits(w, kn, r, x, me, pl)
}

} // verus!
