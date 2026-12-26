//! **The relation between `ctmir::sem_eff`'s memory and the machine's** (docs/x86/design.md §7.4), and how values are passed.
//!
//! **An object has a place of its own in the machine** (`Lie::at`), which is not its MIR address. The two cannot be one number: a moved argument and a result
//! built in place lie where the caller's object does, and MIR has both alive; a constant may lie at several addresses; most locals lie nowhere.
//! The two agree modulo a page, so code that tests an alignment does the same on both sides.
//!
//! **What it cannot say**: that LLVM passes an address as an integer (MIR's is another; `rt_sys6` takes some); a part of a pointer by itself; a heap block
//! whose allocation LLVM removed and that is never freed; two copies of a constant at different offsets in a page.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{heap_ok, own, view};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable};
#[cfg(verus_keep_ghost)]
use crate::whole::mem_apart;
use ctmir::mir::{Body, InstanceDef, MirCrate, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{layout, rigid};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::dec_pv;
use ctmir::sem_eff::{EEnv, Mem, Obj, Prov, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::glob_obj;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::cmp_bs;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys::page_up;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{prim, szal};
#[cfg(verus_keep_ghost)]
use heap::model::*;
use vstd::prelude::*;

verus! {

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

/// The machine's word `x` stands for the pointer `p`: 0 for 0 always, also once the object is dead, as `Option<&T>` is one word and its tag asks whether that is 0.
pub open spec fn ptr_rep(kn: Known, mem: Mem, l: Lie, p: PV, x: nat) -> bool { ptr_at(kn, mem, l, p, x) && (x == 0) == (p.addr == 0) }

/// The object's place and the way in. A pointer to a dead object may be any word; one to an object that lives and is not seen is not allowed.
pub open spec fn ptr_at(kn: Known, mem: Mem, l: Lie, p: PV, x: nat) -> bool {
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

/// Where the aligned word around byte `i` begins, if byte 0 has the address `ph`. An object at an address that is no multiple of 8 has its words elsewhere than
/// at every eighth byte; MIR's address and the machine's are equal modulo 8, so both sides mean the same words.
pub open spec fn word_of(ph: nat, i: int) -> int { i - (ph + i) % 8 }

/// The pointer that this word holds whole.
pub open spec fn word_at(bs: Seq<AB>, ph: nat, i: int) -> Option<PV> {
    let j = word_of(ph, i);
    if 0 <= j && j + 8 <= bs.len() { match dec_pv(bs.subrange(j, j + 8)) { Some(p) => if p.prov is Some { Some(p) } else { None }, None => None } } else { None }
}

/// Byte `i` of `bs` is what `rd` reads there: any byte for an uninitialised one; a pointer counts by the word. Of a part of a pointer nothing is
/// claimed, so a write may cut one in two, and a row that uses what is left is not accepted.
pub open spec fn byte_rep(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, ph: nat, i: int, rd: spec_fn(int) -> u8) -> bool {
    match bs[i] {
        AB::Un => true,
        AB::By(v, None) => rd(i) == v,
        AB::By(_, Some(_)) => word_at(bs, ph, i) matches Some(p) ==> ptr_rep(kn, mem, l, p, rd_le(rd, word_of(ph, i), 8)),
    }
}

pub open spec fn bytes_rep(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, ph: nat, rd: spec_fn(int) -> u8) -> bool {
    forall|i: int| 0 <= i < bs.len() ==> #[trigger] byte_rep(kn, mem, l, bs, ph, i, rd)
}

/// The eight bytes of the word that `x` is in are in `d`, and it is not the last word there is: whatever is mapped ends before the addresses do, so bytes that may be read one
/// by one lie side by side without a wrap (`ef_joined`).
#[verifier::opaque]
pub open spec fn full(d: Set<u64>, x: u64) -> bool { x < 0xffff_ffff_ffff_fff8 && forall|y: u64| y / 8 == x / 8 ==> #[trigger] d.contains(y) }

pub proof fn lemma_full(d: Set<u64>, x: u64, y: u64)
    requires full(d, x), y / 8 == x / 8,
    ensures d.contains(y), full(d, y),
{
    reveal(full);
}

pub proof fn lemma_full_sub(d: Set<u64>, e: Set<u64>, x: u64)
    requires full(d, x), d.subset_of(e),
    ensures full(e, x),
{
    reveal(full);
}

/// Between two multiples of 8 all is in whole words.
pub proof fn lemma_full_in(d: Set<u64>, lo: u64, hi: u64, x: u64)
    requires lo % 8 == 0, hi % 8 == 0, lo <= x < hi, forall|y: u64| lo <= y < hi ==> #[trigger] d.contains(y),
    ensures full(d, x),
{
    reveal(full);
    assert forall|y: u64| y / 8 == x / 8 implies #[trigger] d.contains(y) by { assert(lo <= y < hi); }
}

/// The bytes of a seen object are in whole words that are mapped, and so are those of a copy of a read-only one.
pub proof fn lemma_obj_full(kn: Known, mem: Mem, l: Lie, s: MState, k: nat, x: u64)
    requires mem_rep(kn, mem, l, s), seen(mem, l, k), (l.at)(k)->Some_0 <= x < (l.at)(k)->Some_0 + mem.objs[k as int].size,
    ensures full(s.mem.dom(), x), s.mem.dom().contains(x),
{
    assert(obj_rep(kn, mem, l, mem.objs[k as int], (l.at)(k)->Some_0, s));
    reveal(full);
}

pub proof fn lemma_copy_full(kn: Known, mem: Mem, l: Lie, s: MState, k: nat, a: nat, x: u64)
    requires mem_rep(kn, mem, l, s), kn.copy.contains((k, a)), a <= x < a + mem.objs[k as int].size,
    ensures full(s.mem.dom(), x), s.mem.dom().contains(x),
{
    assert(obj_rep(kn, mem, l, mem.objs[k as int], a, s));
    reveal(full);
}

/// `n` mapped bytes at `a`, not null and without a wrap, and the words that they are in are mapped whole: so an aligned load that has one of them does not trap (`ef_wide`).
pub open spec fn there(s: MState, a: int, n: int) -> bool {
    0 < a && a + n <= u64::MAX && mapped(s, a as u64, n as nat) && forall|x: u64| a <= x < a + n ==> #[trigger] full(s.mem.dom(), x)
}

/// `o` lies at `a`.
pub open spec fn obj_rep(kn: Known, mem: Mem, l: Lie, o: Obj, a: nat, s: MState) -> bool {
    &&& a % 4096 == o.addr % 4096
    &&& there(s, a as int, o.size as int)
    &&& bytes_rep(kn, mem, l, o.bytes, o.addr, mem_rd(s.mem, a as int))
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
    &&& forall|k: int| 0 <= k < mem.maps.len() && !ctmir::sem_eff_sys::is_err((#[trigger] mem.maps[k]).1) ==> mem.maps[k].1 + page_up(mem.maps[k].0) <= 0x1_0000_0000_0000_0000 && mem.maps[k].1 <= u64::MAX
        && mapped(s, mem.maps[k].1 as u64, page_up(mem.maps[k].0)) && writable(s, mem.maps[k].1 as u64, page_up(mem.maps[k].0))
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

} // verus!
