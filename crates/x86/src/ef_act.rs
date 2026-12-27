//! **The relation at a cut** (docs/x86/calls.md §2.4): a pair of configurations as a chain of activations. The one that runs is at a cut, described by an `ef_seg` node over variables;
//! those below wait, each at a call of its code (`Site`), and what is known of them is said by terms over variables alone, so it depends on no memory that has changed since.
//!
//! An activation of the machine is one or more of MIR, those that LLVM inlined. The machine's frames lie one after the other: from the `rsp` of the call up to the return address
//! of the code that waits (`zone`). A function writes to its own frame, to what others may see, and to the area lent to it for its result; so `thm_chain`: what a piece does leaves
//! the waiting ones as they were.
#[cfg(verus_keep_ghost)]
use crate::ef_bare::{argc, args_in};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::arg_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_place::{lemma_owned, owned};
#[cfg(verus_keep_ghost)]
use crate::abi::high;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{lemma_bytes_kept, ptrs_kept};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_ours::ours;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{ptr_rep, seen};
#[cfg(verus_keep_ghost)]
use crate::mem_run::lemma_le_same;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
use crate::tv_glue::Gl;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::sem_eff::{EFr, Mem, Pl, Prov, AB, PV};
use vstd::prelude::*;

verus! {

// ---- the program's table ----

/// Where a part of the result is: from byte `s` of `rax` (or, if `d`, of `rdx`) on, or that many bytes into the area for it.
#[derive(Clone, Copy)]
pub enum Rl { Reg { d: bool, s: u8 }, Area(u64) }

/// `n` bytes of the result: uninitialised, an integer's, or eight that may be a pointer (`ef_val::CK`). In the machine they are a number between `lo` and `hi`: LLVM knows that of a function's result where it is
/// called (a pointer that is never null, a number that is always the same), and leaves out what the caller asks of it.
#[derive(Clone, Copy)]
pub enum Rk { Un, Int, Word }

#[derive(Clone, Copy)]
pub struct Rp { pub n: usize, pub k: Rk, pub at: Rl, pub lo: u64, pub hi: u64 }

/// A function: an instance of MIR and its machine code. `hs`: where its frame has objects that others may see, the same at all its cuts. A call takes at most `need` bytes of
/// stack below its return address, those of the calls it makes counted; those that it makes of itself take `rec` bytes each instead, and there are never more than `LEVELS` activations of it. `area`: it writes its result to that many bytes at the address in `rdi`, and if `sees`, it has objects
/// there that others may see before it returns. `never`: it does not return. `res`: the bytes of
/// its result from the first on. `raws`: where in its frame (how far below the entry's `rsp`, and how many bytes) it may read what nobody has written (`ef_raw`). `still`: it writes to its own frame alone, frees blocks and makes none, and so do all that it calls.
pub struct Fun { pub inst: usize, pub g: Gl, pub hs: Vec<Hole>, pub need: u64, pub rec: u64, pub area: Option<u64>, pub sees: bool, pub never: bool, pub still: bool, pub keeps: bool, pub res: Vec<Rp>, pub raws: Vec<(u64, u8)> }

/// A call in the code of `funs[f]`, to `funs[to]`, and what is known of the caller until it returns, over an arena of its own whose variables past the entry's are `nv` in number:
/// `m` is the machine's state after the return (of the registers only those are known that a callee preserves), `st` MIR's, with the caller at the block of the call. The result
/// goes to `dest`, if there is one (the glue of a drop has none), and MIR on to block `next`, if the callee may return; `area`: the address of the area lent. `kept`: what the caller has written to the area that it was given itself (`Slot::off` from its start),
/// which the callee leaves alone. `bare`: what it has written to holes of its frame (`Slot::off` below the entry's `rsp`) where no object is that others may see: nobody else writes there.
pub struct Site { pub f: usize, pub to: usize, pub a: Arena, pub facts: Vec<Fact>, pub m: MS, pub st: SSt, pub nv: usize, pub area: usize, pub dest: Option<SPl>, pub next: Option<usize>, pub kept: Vec<Slot>, pub bare: Vec<Slot>, pub cans: Vec<Rd> }

/// `n` bytes at the term `t`, which may be read (`ef_cans`); `w`: what the first of them are, as long as they are none of the allocator's; `h`: so many of them are none of its now.
pub struct Rd { pub t: usize, pub n: u64, pub w: Option<Old>, pub h: u64 }

/// `n` bytes with the value of the term `t`.
#[derive(Clone, Copy)]
pub struct Old { pub n: u8, pub t: usize }

/// What the list says is in a place is said only of bytes that it says are none of the allocator's.
pub open spec fn olds_held(es: Seq<Rd>) -> bool { forall|i: int| 0 <= i < es.len() ==> old_held(#[trigger] es[i]) }

pub open spec fn old_held(e: Rd) -> bool { e.w matches Some(o) ==> o.n <= e.h }

/// The list says what is in some of its places.
pub open spec fn has_old(es: Seq<Rd>) -> bool { exists|i: int| 0 <= i < es.len() && (#[trigger] es[i]).w is Some }

/// It says of some that they are none of the allocator's.
pub open spec fn has_held(es: Seq<Rd>) -> bool { exists|i: int| 0 <= i < es.len() && (#[trigger] es[i]).h > 0 }

/// It says what is in a place only where it says that the place is held.
pub open spec fn backed(es: Seq<Rd>) -> bool { forall|i: int| 0 <= i < es.len() ==> ((#[trigger] es[i]).w matches Some(o) ==> o.n <= es[i].h) }

/// A waiting activation: its call, its frame, its variables, the MIR objects of its private ones, its first activation of MIR, how many objects there were at the call, and how many when it
/// was called itself, with `given`, the bytes of the area that it got for its result; `c`: of its instance, how many activations of MIR are below it.
pub struct Act { pub t: nat, pub lay: Layout, pub vs: Seq<u64>, pub ob: Seq<nat>, pub lo: nat, pub len: nat, pub from: nat, pub given: ISet<u64>, pub c: nat }

/// The activation that another waits for: `funs[f]`.
pub struct Up { pub f: nat, pub lay: Layout, pub vs: Seq<u64>, pub lo: nat }

pub struct Tab { pub funs: Seq<Fun>, pub sites: Seq<Site> }

pub open spec fn site(t: Tab, a: Act) -> Site { t.sites[a.t as int] }

pub open spec fn fun(t: Tab, a: Act) -> Fun { t.funs[site(t, a).f as int] }

// ---- functions that call themselves ----

/// How many activations of one instance MIR may have at once: a tree that the shipped functions descend is at most 126 high (`byteq::avl::wf`), as for the bound of the stack (runtime.md §7).
pub spec const LEVELS: nat = 127;

/// The activations of instance `i` in `stk`.
pub open spec fn times(stk: Seq<EFr>, i: nat) -> nat
    decreases stk.len(),
{
    if stk.len() == 0 { 0 } else { times(stk.drop_last(), i) + if stk.last().inst == i { 1nat } else { 0 } }
}

/// MIR has gone deeper than the stack is measured for.
pub open spec fn sunk(stk: Seq<EFr>) -> bool { exists|i: nat| #[trigger] times(stk, i) > LEVELS }

/// The stack that an activation of `u` needs, where `c` others of its instance are below it.
pub open spec fn down(u: Fun, c: nat) -> int { u.need + u.rec * (LEVELS - 1 - c) }

/// A call of `u2` by `u`, `d` bytes below its return address, fits in what the caller has left; `same`: it calls itself. A tail jump makes room for MIR's locals too (`ef_few`).
pub open spec fn has_left(u: Fun, u2: Fun, same: bool, d: u64) -> bool { if same { d <= u.rec && 16 <= u.rec } else { d + down(u2, 0) <= u.need && 16 + down(u2, 0) <= u.need } }

pub proof fn lemma_down(u: Fun, u2: Fun, same: bool, d: u64, c: nat, c2: nat)
    requires has_left(u, u2, same, d), c < LEVELS, c2 < LEVELS, same ==> u2 == u && c2 >= c + 1,
    ensures d + down(u2, c2) <= down(u, c), 16 + down(u2, c2) <= down(u, c),
{
    let (r, r2, n) = (u.rec as int, u2.rec as int, LEVELS - 1);
    assert(r * (n - c) >= 0) by (nonlinear_arith) requires r >= 0, n - c >= 0;
    if same { assert(r * (n - c) >= r * (n - c2) + r) by (nonlinear_arith) requires r >= 0, n - c >= n - c2 + 1; } else { assert(r2 * (n - c2) <= r2 * (n - 0)) by (nonlinear_arith) requires r2 >= 0, c2 >= 0; }
}

pub proof fn lemma_down_need(u: Fun, c: nat)
    requires c < LEVELS,
    ensures down(u, c) >= u.need,
{
    let (r, n) = (u.rec as int, LEVELS - 1 - c);
    assert(r * n >= 0) by (nonlinear_arith) requires r >= 0, n >= 0;
}

/// More of the stack has no fewer of them.
pub proof fn lemma_times(stk: Seq<EFr>, lo: int, hi: int, i: nat)
    requires 0 <= lo <= hi <= stk.len(),
    ensures times(stk.take(lo), i) <= times(stk.take(hi), i), forall|j: int| lo <= j < hi && (#[trigger] stk[j]).inst == i ==> times(stk.take(lo), i) + 1 <= times(stk.take(hi), i),
    decreases hi - lo,
{
    if lo < hi {
        lemma_times(stk, lo, hi - 1, i);
        assert(stk.take(hi).drop_last() =~= stk.take(hi - 1));
        assert(stk.take(hi).last() == stk[hi - 1]);
    }
}

/// A valuation for terms without memory.
pub open spec fn q_of(vs: Seq<u64>) -> Rho { Rho { vars: vs, ..rho0() } }

pub open spec fn tv(t: Tab, a: Act, i: usize) -> u64 { val(site(t, a).a.ns@, q_of(a.vs), i) }

/// `rsp` after the return.
pub open spec fn sp_of(t: Tab, a: Act) -> u64 { tv(t, a, site(t, a).m.g@[4]) }

/// The registers that a callee preserves (psABI Figure 3.4), besides `rsp`.
pub open spec fn saved(r: int) -> bool { r == 3 || r == 5 || 12 <= r < 16 }

/// The frame of a waiting activation with its return address.
pub open spec fn zone(t: Tab, a: Act, x: u64) -> bool { sp_of(t, a) <= x < a.lay.rsp + 8 }

/// Byte `x` is in the area that `a` lent.
pub open spec fn lent(t: Tab, a: Act, x: u64) -> bool { t.funs[site(t, a).to as int].area matches Some(n) && tv(t, a, site(t, a).area) <= x < tv(t, a, site(t, a).area) + n }

// ---- one that waits ----

/// The bytes at `off` below the return address are in the frame, in no hole and not in the area lent.
pub open spec fn slot_apart(t: Tab, a: Act, k: Slot) -> bool {
    n_ok(k.n) && k.n <= k.off && sp_of(t, a) + k.off <= a.lay.rsp && off_holes(fun(t, a).hs@, k.off, k.n)
        && forall|x: u64| a.lay.rsp - k.off <= x < a.lay.rsp - k.off + k.n ==> !#[trigger] lent(t, a, x)
}

/// Where the bytes `k` of the area that `a` was given are.
pub open spec fn kept_at(a: Act, k: Slot) -> u64 { wrap(a.vs[V_GPR + 7] + k.off) }

/// They are in it, no object that others may see is there, and they are not lent on.
pub open spec fn kept_apart(t: Tab, a: Act, k: Slot) -> bool {
    n_ok(k.n) && !fun(t, a).sees && (fun(t, a).area matches Some(z) && k.off + k.n <= z && a.vs[V_GPR + 7] + z <= u64::MAX)
        && forall|x: u64| kept_at(a, k) <= x < kept_at(a, k) + k.n ==> !#[trigger] lent(t, a, x)
}

/// The bytes `k` below the return address are in the frame, and not lent; they may be in a hole.
pub open spec fn bare_apart(t: Tab, a: Act, k: Slot) -> bool {
    n_ok(k.n) && k.n <= k.off && sp_of(t, a) + k.off <= a.lay.rsp && forall|x: u64| a.lay.rsp - k.off <= x < a.lay.rsp - k.off + k.n ==> !#[trigger] lent(t, a, x)
}

/// Byte `x` is one of them.
pub open spec fn bared(t: Tab, a: Act, x: u64) -> bool { exists|i: int| 0 <= i < site(t, a).bare@.len() && #[trigger] bare_has(a, site(t, a).bare@[i], x) }

pub open spec fn bare_has(a: Act, k: Slot, x: u64) -> bool { a.lay.rsp - k.off <= x < a.lay.rsp - k.off + k.n }

/// What the table's checks give, whatever the memory.
#[verifier::opaque]
pub open spec fn act_ok(t: Tab, a: Act) -> bool {
    let (c, f) = (site(t, a), fun(t, a));
    &&& a.t < t.sites.len() && c.f < t.funs.len() && c.to < t.funs.len()
    &&& a.vs.len() == V_CUT + c.nv && a.vs[V_RET as int] == a.lay.ret && a.vs[V_RSP as int] == a.lay.rsp && a.vs[V_BASE as int] == a.lay.base && a.vs[V_FS as int] == a.lay.fs
    &&& facts_ok(c.a.ns@, q_of(a.vs), c.facts@) && forall|k: int| 0 <= k < V_CUT - V_ARG && k < a.lay.args.len() ==> #[trigger] a.vs[V_ARG + k] == a.lay.args[k]
    &&& a.lay.rsp % 16 == 8 && a.lay.rsp + 8 <= u64::MAX && f.g.stk <= a.lay.rsp && a.lay.rsp - f.g.stk <= sp_of(t, a) && if c.m.pc == OUT { sp_of(t, a) == a.lay.rsp + 8 } else { sp_of(t, a) <= a.lay.rsp }
    &&& forall|i: int| 0 <= i < c.m.stk@.len() ==> slot_apart(t, a, #[trigger] c.m.stk@[i])
    &&& forall|i: int| 0 <= i < c.kept@.len() ==> kept_apart(t, a, #[trigger] c.kept@[i])
    &&& forall|i: int| 0 <= i < c.bare@.len() ==> bare_apart(t, a, #[trigger] c.bare@[i])
    &&& forall|j: int| 0 <= j < f.hs@.len() ==> (#[trigger] f.hs@[j]).n <= f.hs@[j].off
    &&& forall|i: int| 0 <= i < a.ob.len() ==> a.from <= #[trigger] a.ob[i] < a.len
    &&& forall|x: u64| #[trigger] lent(t, a, x) ==> !(a.lay.rsp <= x < a.lay.rsp + 8)
    &&& a.from <= a.len && c.st.frs@.len() > 0 && c.st.frs@[0].inst == f.inst && has_left(f, t.funs[c.to as int], c.to == c.f, 0)
    &&& (has_old(c.cans@) || f.still ==> t.funs[c.to as int].still) && (has_held(c.cans@) || f.keeps ==> t.funs[c.to as int].keeps)
    &&& forall|j: int| 0 <= j < f.hs@.len() ==> sp_of(t, a) + (#[trigger] f.hs@[j]).off <= a.lay.rsp
}

/// Its frame in the machine's memory: the return address and the slots, and what it wrote to its area. After a tail jump there is none: the callee's return address is this one's.
#[verifier::opaque]
pub open spec fn act_mem(t: Tab, a: Act, mem: Map<u64, u8>) -> bool {
    &&& site(t, a).m.pc != OUT ==> le_bytes(mem, a.lay.rsp, 8) == a.lay.ret
    &&& forall|i: int| 0 <= i < site(t, a).m.stk@.len() ==> {
        let k = #[trigger] site(t, a).m.stk@[i];
        le_bytes(mem, (a.lay.rsp - k.off) as u64, k.n as nat) == tv(t, a, k.t)
    }
    &&& forall|i: int| 0 <= i < site(t, a).kept@.len() ==> kept_held(t, a, mem, #[trigger] site(t, a).kept@[i])
    &&& forall|i: int| 0 <= i < site(t, a).bare@.len() ==> bare_held(t, a, mem, #[trigger] site(t, a).bare@[i])
    &&& forall|i: int| 0 <= i < site(t, a).cans@.len() ==> mapped(mem, tv(t, a, (#[trigger] site(t, a).cans@[i]).t), site(t, a).cans@[i].n)
}

/// The bytes `[x, x + n)` are in the machine's memory.
pub open spec fn mapped(mem: Map<u64, u8>, x: u64, n: u64) -> bool { x + n <= 0x1_0000_0000_0000_0000 && forall|b: u64| x <= b < x + n ==> #[trigger] mem.dom().contains(b) && crate::eff_abi::full(mem.dom(), b) }

pub open spec fn kept_held(t: Tab, a: Act, mem: Map<u64, u8>, k: Slot) -> bool { le_bytes(mem, kept_at(a, k), k.n as nat) == tv(t, a, k.t) }

pub open spec fn bare_held(t: Tab, a: Act, mem: Map<u64, u8>, k: Slot) -> bool { le_bytes(mem, (a.lay.rsp - k.off) as u64, k.n as nat) == tv(t, a, k.t) }

pub open spec fn vw(kn: Known, mem: Mem, l: Lie, a: Act) -> Vw { Vw { kn, mem, l, ob: a.ob } }

/// Its activations of MIR, and its private objects.
#[verifier::opaque]
pub open spec fn act_mir(t: Tab, a: Act, kn: Known, mem: Mem, l: Lie, stk: Seq<EFr>) -> bool {
    let (c, v, q) = (site(t, a), vw(kn, mem, l, a), q_of(a.vs));
    &&& forall|i: int| 0 <= i < c.st.frs@.len() ==> a.lo + i < stk.len() && fr_ok(v, c.a.ns@, q, #[trigger] c.st.frs@[i], stk[a.lo + i])
    &&& obs_ok(v, c.a.ns@, q, c.st.obs@) && owned(v) && a.c == times(stk.take(a.lo as int), fun(t, a).inst as nat)
    &&& a.lo + c.st.frs@.len() < stk.len()
    &&& forall|i: int, x: int| 0 <= i < a.lo && 0 <= x < stk[i].locs.len() ==> #[trigger] stk[i].locs[x] < a.from
}

/// Where the result of the call goes.
pub open spec fn act_dest(t: Tab, a: Act, kn: Known, mem: Mem, l: Lie, back: (Option<Pl>, Option<nat>)) -> bool {
    to_ok(vw(kn, mem, l, a), site(t, a).a.ns@, q_of(a.vs), site(t, a).dest, back.0) && crate::ef_state::opt_nat(site(t, a).next, back.1)
}

/// Why byte `x` of the frame may be one of the seen object `k`.
pub open spec fn on_zone(t: Tab, a: Act, mem: Mem, k: nat, x: u64) -> bool {
    in_hole(fun(t, a).hs@, a.lay, x) || (lent(t, a, x) && k >= a.len)
}

/// What others may see in its frame is of no activation below, and is in its holes, or was made in the area lent since; it is not at the return address. In the area
/// that it was given are its own objects, if it has any there, and those made since the call in what it lent on. None has a byte of `Site::bare`.
#[verifier::opaque]
pub open spec fn act_clear(t: Tab, a: Act, mem: Mem, l: Lie) -> bool {
    forall|k: nat, x: u64| #[trigger] on_obj(mem, l, k, x) ==> (zone(t, a, x) ==> k >= a.from && on_zone(t, a, mem, k, x)) && (a.given.contains(x) ==> k >= a.from && (fun(t, a).sees || (k >= a.len && lent(t, a, x)))) && !bared(t, a, x)
}

// ---- the chain ----

/// Slot `j` is the callee's argument word `k`, where the callee's `rsp` is `d` bytes below the return address of the caller.
pub open spec fn arg_slot(stk: Seq<Slot>, d: int, k: int, j: int) -> bool { 0 <= j < stk.len() && stk[j].off + 8 + 8 * k == d && stk[j].n == 8 }

/// The callee's argument word `k` is one of the slots of the caller's cut after the call: so it stays while the callee runs, and no object that others may see is there.
pub open spec fn arg_kept(t: Tab, a: Act, args: Seq<u64>, k: int) -> bool {
    exists|j: int| #[trigger] arg_slot(site(t, a).m.stk@, a.lay.rsp - sp_of(t, a) + 8, k, j) && tv(t, a, site(t, a).m.stk@[j].t) == args[k]
}

/// `a` waits for `u`.
#[verifier::opaque]
pub open spec fn link(t: Tab, a: Act, u: Up) -> bool {
    let c = site(t, a);
    &&& c.to == u.f && u.lo == a.lo + c.st.frs@.len()
    &&& u.lay.ret == ret_to(a.lay, c.m.pc) && u.lay.rsp + 8 == sp_of(t, a) && u.lay.base == a.lay.base && u.lay.fs == a.lay.fs
    &&& forall|r: int| 0 <= r < 16 && saved(r) ==> u.vs[V_GPR + r] == tv(t, a, #[trigger] c.m.g@[r])
    &&& t.funs[u.f as int].area is Some ==> u.vs[V_GPR + 7] == tv(t, a, c.area)
    &&& u.lay.args.len() == argc(t.funs[u.f as int].g.gs@) && forall|k: int| 0 <= k < u.lay.args.len() ==> #[trigger] arg_kept(t, a, u.lay.args, k)
}

pub open spec fn up_of(t: Tab, a: Act) -> Up { Up { f: site(t, a).f as nat, lay: a.lay, vs: a.vs, lo: a.lo } }

/// The activation above `acts[i]`; `u`: the one that runs.
pub open spec fn above(t: Tab, acts: Seq<Act>, u: Up, i: int) -> Up { if i + 1 < acts.len() { up_of(t, acts[i + 1]) } else { u } }

pub open spec fn back_of(stk: Seq<EFr>, lo: nat) -> (Option<Pl>, Option<nat>) { (stk[lo as int].dest, stk[lo as int].next) }

/// The function that the program begins with does not return and has none of MIR's activations below it, and each one's objects are counted from its call.
#[verifier::opaque]
pub open spec fn rooted(t: Tab, acts: Seq<Act>, u: Up) -> bool {
    &&& above(t, acts, u, -1).lo == 0 && t.funs[above(t, acts, u, -1).f as int].never && t.funs[above(t, acts, u, -1).f as int].area is None && above(t, acts, u, -1).lay.args.len() == 0
    &&& forall|i: int| 0 <= i < acts.len() ==> since_ok(acts.take(i), (#[trigger] acts[i]).from) && acts[i].given == lent_of(t, acts.take(i))
}

/// What holds of the chain below `u` whatever the memories are.
#[verifier::opaque]
pub open spec fn chain(t: Tab, acts: Seq<Act>, u: Up) -> bool {
    &&& rooted(t, acts, u)
    &&& forall|i: int| 0 <= i < acts.len() ==> #[trigger] act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u, i))
    &&& forall|i: int, j: int| 0 <= i < j < acts.len() ==> (#[trigger] acts[i]).len <= (#[trigger] acts[j]).len && acts[j].lay.rsp + 8 <= sp_of(t, acts[i])
    // an area is lent from the lender's frame, or it is the one that was lent to him
    &&& forall|i: int, j: int, x: u64| 0 <= i < j < acts.len() && #[trigger] lent(t, acts[j], x) && #[trigger] zone(t, acts[i], x) ==> lent(t, acts[i], x)
    &&& forall|i: int, j: int, x: u64| 0 <= i < j < acts.len() && #[trigger] lent(t, acts[j], x) && #[trigger] acts[i].given.contains(x) ==> lent(t, acts[i], x)
}

/// What holds of it in a pair of memories.
#[verifier::opaque]
pub open spec fn waits(t: Tab, acts: Seq<Act>, u: Up, kn: Known, mem: Mem, l: Lie, stk: Seq<EFr>, mm: Map<u64, u8>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> {
        let a = #[trigger] acts[i];
        act_mem(t, a, mm) && act_mir(t, a, kn, mem, l, stk) && act_clear(t, a, mem, l) && act_dest(t, a, kn, mem, l, back_of(stk, above(t, acts, u, i).lo))
    }
}

/// While the bytes at `at` are all of `lv`, `mem` has there the value `x`.
pub open spec fn old_at(lv: ISet<u64>, mem: Map<u64, u8>, at: u64, n: u8, x: u64) -> bool { lv_at(lv, at, n as u64) ==> le_bytes(mem, at, n as nat) == x }

/// `Rho::lv` of the caller's next piece when the callee returns to `a`.
pub open spec fn lv_of(t: Tab, a: Act, kn: Known, heap: bool, mm: Map<u64, u8>) -> ISet<u64> { ISet::new(|x: u64| (fun(t, a).sees || !a.given.contains(x)) && (ours(kn, heap, mm, x) || a.given.contains(x) || in_hole(fun(t, a).hs@, a.lay, x))) }

pub open spec fn old_waits(t: Tab, a: Act, e: Rd, lv: ISet<u64>, mm: Map<u64, u8>) -> bool {
    e.h <= e.n && lv_at(lv, tv(t, a, e.t), e.h) && (e.w matches Some(o) ==> n_ok(o.n) && o.n <= e.n && old_at(lv, mm, tv(t, a, e.t), o.n, tv(t, a, o.t)))
}

/// What the sites say is in the places that may be read is there.
#[verifier::opaque]
pub open spec fn olds_wait(t: Tab, acts: Seq<Act>, kn: Known, heap: bool, mm: Map<u64, u8>) -> bool {
    forall|i: int, j: int| 0 <= i < acts.len() && 0 <= j < site(t, acts[i]).cans@.len() ==> old_waits(t, acts[i], #[trigger] site(t, #[trigger] acts[i]).cans@[j], lv_of(t, acts[i], kn, heap, mm), mm)
}

/// The private objects of all that wait.
pub open spec fn rest_of(acts: Seq<Act>) -> ISet<nat> { ISet::new(|k: nat| exists|i: int| 0 <= i < acts.len() && (#[trigger] acts[i]).ob.contains(k)) }

pub open spec fn lent_of(t: Tab, acts: Seq<Act>) -> ISet<u64> { ISet::new(|x: u64| acts.len() > 0 && lent(t, acts.last(), x)) }

/// The number of objects when the activation above `acts` was called.
pub open spec fn since_ok(acts: Seq<Act>, n: nat) -> bool { acts.len() > 0 ==> n == acts.last().len }

/// What `Rho::may` is at a cut, and nothing else: the bytes of the seen objects, of the read-only globals, the area lent, the holes of the function's own frame, and to read, more (`ef_cut::may_has`).
pub open spec fn may_is(may: ISet<(u64, bool)>, hs: Seq<Hole>, lay: Layout, kn: Known, mem: Mem, l: Lie, lent: ISet<u64>) -> bool {
    forall|x: u64, w: bool| #[trigger] may.contains((x, w)) ==> (exists|k: nat| #[trigger] on_obj(mem, l, k, x) && (w ==> mem.objs[k as int].wr)) || !w || lent.contains(x) || in_hole(hs, lay, x)
}

// ---- the arguments on the stack ----

/// Byte `x` is of an argument that the call at `lay` got on the stack.
pub open spec fn sent(lay: Layout, x: int) -> bool { lay.rsp + 8 <= x < high(lay) }

/// The slot of the caller's cut that byte `x` is in.
proof fn lemma_sent_slot(t: Tab, a: Act, u: Up, x: u64) -> (r: (int, int))
    requires act_ok(t, a), link(t, a, u), sent(u.lay, x as int),
    ensures ({
        let (k, j) = r;
        &&& 0 <= k < u.lay.args.len() && arg_slot(site(t, a).m.stk@, a.lay.rsp - sp_of(t, a) + 8, k, j) && slot_apart(t, a, site(t, a).m.stk@[j])
        &&& a.lay.rsp - site(t, a).m.stk@[j].off <= x < a.lay.rsp - site(t, a).m.stk@[j].off + 8
    }),
{
    reveal(act_ok);
    reveal(link);
    let k = (x - (u.lay.rsp + 8)) / 8;
    assert(arg_kept(t, a, u.lay.args, k));
    let j = choose|j: int| #[trigger] arg_slot(site(t, a).m.stk@, a.lay.rsp - sp_of(t, a) + 8, k, j) && tv(t, a, site(t, a).m.stk@[j].t) == u.lay.args[k];
    assert(slot_apart(t, a, site(t, a).m.stk@[j]));
    (k, j)
}

/// **What the running one got on the stack is there**, in the frame of the one that waits for it.
pub proof fn lemma_sent(t: Tab, a: Act, u: Up, s: MState)
    requires act_ok(t, a), link(t, a, u), act_mem(t, a, s.mem), forall|x: u64| #[trigger] zone(t, a, x) ==> s.mem.dom().contains(x),
    ensures args_in(u.lay, s), high(u.lay) <= a.lay.rsp + 8,
{
    reveal(act_mem);
    assert(u.lay.rsp + 8 == sp_of(t, a) && sp_of(t, a) <= a.lay.rsp + 8 && a.lay.rsp + 8 <= u64::MAX) by { reveal(link); reveal(act_ok); }
    assert forall|k: int| 0 <= k < u.lay.args.len() implies #[trigger] arg_ok(k, u.lay, s) && u.lay.rsp + 16 + 8 * k <= a.lay.rsp by {
        assert(arg_kept(t, a, u.lay.args, k)) by { reveal(link); }
        let c = site(t, a).m.stk@;
        let j = choose|j: int| #[trigger] arg_slot(c, a.lay.rsp - sp_of(t, a) + 8, k, j) && tv(t, a, c[j].t) == u.lay.args[k];
        assert(slot_apart(t, a, c[j])) by { reveal(act_ok); }
        assert(le_bytes(s.mem, (a.lay.rsp - c[j].off) as u64, 8) == tv(t, a, c[j].t));
        assert((a.lay.rsp - c[j].off) as u64 == (u.lay.rsp + 8 + 8 * k) as u64);
        assert forall|x: u64| u.lay.rsp + 8 + 8 * k <= x < u.lay.rsp + 16 + 8 * k implies #[trigger] s.mem.dom().contains(x) by { assert(zone(t, a, x)); }
    }
    if u.lay.args.len() > 0 { assert(arg_ok(u.lay.args.len() - 1, u.lay, s)); }
}

/// No object that others may see is there, and it is not lent.
pub proof fn lemma_sent_lone(t: Tab, a: Act, u: Up, mem: Mem, l: Lie)
    requires act_ok(t, a), link(t, a, u), act_clear(t, a, mem, l),
    ensures forall|x: u64| sent(u.lay, x as int) ==> !#[trigger] lent(t, a, x), forall|k: nat, x: u64| #[trigger] on_obj(mem, l, k, x) ==> !sent(u.lay, x as int),
{
    assert forall|x: u64| sent(u.lay, x as int) implies !#[trigger] lent(t, a, x) by { let _ = lemma_sent_slot(t, a, u, x); }
    assert forall|k: nat, x: u64| #[trigger] on_obj(mem, l, k, x) implies !sent(u.lay, x as int) by {
        if sent(u.lay, x as int) {
            let (i, j) = lemma_sent_slot(t, a, u, x);
            assert(zone(t, a, x)) by { reveal(link); }
            reveal(act_clear);
            assert(on_zone(t, a, mem, k, x));
            assert(!lent(t, a, x));
            assert(in_hole(fun(t, a).hs@, a.lay, x));
            assert(off_holes(fun(t, a).hs@, site(t, a).m.stk@[j].off, 8));
            assert(forall|h: int| 0 <= h < fun(t, a).hs@.len() ==> (#[trigger] fun(t, a).hs@[h]).n <= fun(t, a).hs@[h].off) by { reveal(act_ok); }
        }
    }
}

// ---- a piece leaves them alone ----

/// The state of a pair that the piece began in: `b`'s.
pub open spec fn starts(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>) -> bool {
    &&& chain(t, acts, u) && waits(t, acts, u, b.kn, b.mem0, b.l0, stk, b.s0.mem)
    &&& u.lay == b.lay && u.lo == b.low.len() && b.low == stk.take(u.lo as int) && u.lo < stk.len() && back_of(stk, u.lo) == b.back
    &&& b.rest == rest_of(acts) && b.lent == lent_of(t, acts) && since_ok(acts, b.since)
    &&& may_is(b.q.may, hs, b.lay, b.kn, b.mem0, b.l0, b.lent) && forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j]).n <= hs[j].off
    &&& b.lay.rsp <= b.z.rsp0 && below(acts, b.z.rsp0 + 8) && olds_wait(t, acts, b.kn, b.l0.heap, b.s0.mem)
}

/// Those that wait stand below `top`, and what is lent to each is above its frame and below `top`: `ef_cut::stands` of each.
pub open spec fn below(acts: Seq<Act>, top: int) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> (#[trigger] acts[i]).lay.rsp + 8 <= top && forall|x: u64| #[trigger] acts[i].given.contains(x) ==> acts[i].lay.rsp + 8 <= x < top
}

/// The stack from the return address of the one that runs up to that of the first function of the run: it holds the frames of those that wait.
pub open spec fn higher(b: Bk, x: u64) -> bool { b.lay.rsp <= x < b.z.rsp0 + 8 }

/// There the machine wrote only where `may` lets it.
pub open spec fn wrote(b: Bk, mm: Map<u64, u8>) -> bool { b.s0.mem.dom().subset_of(mm.dom()) && forall|x: u64| higher(b, x) && !b.q.may.contains((x, true)) ==> #[trigger] mm[x] == b.s0.mem[x] }

/// Of `reach`, what concerns those that wait: a new object that may be written and lies there is where `may` has room for it.
pub open spec fn reach_up(b: Bk, v: Vw) -> bool {
    forall|k: nat, x: u64| #[trigger] on_obj(v.mem, v.l, k, x) && v.mem.objs[k as int].wr && higher(b, x) && !seen(b.mem0, b.l0, k) ==> b.q.may.contains((x, true)) && k >= b.since
}

pub proof fn lemma_reach_up(b: Bk, v: Vw)
    requires reach(b, v), calm(b, v),
    ensures reach_up(b, v),
{
}

/// A byte of the frame of one that waits, neither in a hole nor in the area lent, is as it was.
proof fn lemma_kept(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, x: u64)
    requires
        starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(), zone(t, acts[i], x), !in_hole(fun(t, acts[i]).hs@, acts[i].lay, x), !lent(t, acts[i], x),
    ensures mm[x] == b.s0.mem[x],
{
    let a = acts[i];
    lemma_zones(t, acts, u, i);
    assert(higher(b, x));
    if b.q.may.contains((x, true)) {
        if exists|k: nat| #[trigger] on_obj(b.mem0, b.l0, k, x) && b.mem0.objs[k as int].wr {
            let k = choose|k: nat| #[trigger] on_obj(b.mem0, b.l0, k, x) && b.mem0.objs[k as int].wr;
            assert(act_clear(t, a, b.mem0, b.l0)) by { reveal(waits); }
            reveal(act_clear);
        } else if b.lent.contains(x) {
            if i < acts.len() - 1 { reveal(chain); assert(lent(t, acts[acts.len() - 1], x)); }
        }
    }
}

/// The area that one that waits was given is its caller's to lend.
proof fn lemma_given(t: Tab, acts: Seq<Act>, u: Up, i: int, x: u64)
    requires chain(t, acts, u), 0 <= i < acts.len(), fun(t, acts[i]).area matches Some(z) && acts[i].vs[V_GPR + 7] <= x < acts[i].vs[V_GPR + 7] + z,
    ensures acts[i].given.contains(x),
{
    reveal(chain);
    reveal(rooted);
    assert(acts[i].given == lent_of(t, acts.take(i)));
    if i > 0 {
        assert(act_ok(t, acts[i - 1]) && link(t, acts[i - 1], above(t, acts, u, i - 1)));
        reveal(link);
        assert(acts.take(i).last() == acts[i - 1]);
        assert(lent(t, acts[i - 1], x));
    }
}

/// A byte of the area that one that waits was given, which it has not lent on, is as it was.
proof fn lemma_given_same(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, x: u64)
    requires starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(), acts[i].given.contains(x), !fun(t, acts[i]).sees, !lent(t, acts[i], x),
    ensures mm[x] == b.s0.mem[x],
{
    let a = acts[i];
    lemma_zones(t, acts, u, i);
    assert(higher(b, x));
    if b.q.may.contains((x, true)) {
        if exists|k: nat| #[trigger] on_obj(b.mem0, b.l0, k, x) && b.mem0.objs[k as int].wr {
            assert(act_clear(t, a, b.mem0, b.l0)) by { reveal(waits); }
            reveal(act_clear);
        } else if b.lent.contains(x) {
            if i < acts.len() - 1 { reveal(chain); assert(lent(t, acts[acts.len() - 1], x)); }
        }
    }
}

/// What it wrote there is there.
proof fn lemma_kept_same(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, k: Slot)
    requires starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(), kept_apart(t, acts[i], k),
    ensures le_bytes(mm, kept_at(acts[i], k), k.n as nat) == le_bytes(b.s0.mem, kept_at(acts[i], k), k.n as nat),
{
    let (a, p) = (acts[i], kept_at(acts[i], k));
    assert forall|d: int| 0 <= d < k.n implies mm[#[trigger] wrap(p + d)] == b.s0.mem[wrap(p + d)] by {
        let x = wrap(p + d);
        assert(x == a.vs[V_GPR + 7] + k.off + d);
        assert(!lent(t, a, x));
        lemma_given(t, acts, u, i, x);
        lemma_given_same(t, acts, u, hs, b, stk, mm, i, x);
    }
    lemma_le_same(mm, b.s0.mem, p, k.n as nat);
}

/// The bytes of `Site::bare` are of the frame.
pub proof fn lemma_bared(t: Tab, a: Act, x: u64)
    requires act_ok(t, a), bared(t, a, x),
    ensures zone(t, a, x), !lent(t, a, x),
{
    reveal(act_ok);
    let i = choose|i: int| 0 <= i < site(t, a).bare@.len() && #[trigger] bare_has(a, site(t, a).bare@[i], x);
    assert(bare_apart(t, a, site(t, a).bare@[i]));
}

/// Such a byte is as it was.
proof fn lemma_bare_same(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, x: u64)
    requires starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(), bared(t, acts[i], x),
    ensures mm[x] == b.s0.mem[x],
{
    let a = acts[i];
    lemma_zones(t, acts, u, i);
    lemma_bared(t, a, x);
    assert(higher(b, x));
    if b.q.may.contains((x, true)) {
        if exists|k: nat| #[trigger] on_obj(b.mem0, b.l0, k, x) && b.mem0.objs[k as int].wr {
            assert(act_clear(t, a, b.mem0, b.l0)) by { reveal(waits); }
            reveal(act_clear);
        } else if b.lent.contains(x) {
            if i < acts.len() - 1 { reveal(chain); assert(lent(t, acts[acts.len() - 1], x)); }
        }
    }
}

proof fn lemma_bare_held(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, j: int)
    requires starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(), 0 <= j < site(t, acts[i]).bare@.len(), bare_held(t, acts[i], b.s0.mem, site(t, acts[i]).bare@[j]),
    ensures bare_held(t, acts[i], mm, site(t, acts[i]).bare@[j]),
{
    let (a, k) = (acts[i], site(t, acts[i]).bare@[j]);
    lemma_zones(t, acts, u, i);
    assert(bare_apart(t, a, k) && a.lay.rsp + 8 <= u64::MAX) by { reveal(act_ok); }
    let p = (a.lay.rsp - k.off) as u64;
    assert forall|d: int| 0 <= d < k.n implies mm[#[trigger] wrap(p + d)] == b.s0.mem[wrap(p + d)] by {
        assert(bare_has(a, k, wrap(p + d)));
        lemma_bare_same(t, acts, u, hs, b, stk, mm, i, wrap(p + d));
    }
    lemma_le_same(mm, b.s0.mem, p, k.n as nat);
}

/// The frame of the one that runs is below the frames of those that wait.
pub proof fn lemma_zones(t: Tab, acts: Seq<Act>, u: Up, i: int)
    requires chain(t, acts, u), 0 <= i < acts.len(),
    ensures u.lay.rsp + 8 <= sp_of(t, acts[i]), act_ok(t, acts[i]), sp_of(t, acts[i]) <= acts[i].lay.rsp + 8, site(t, acts[i]).m.pc != OUT ==> sp_of(t, acts[i]) <= acts[i].lay.rsp,
{
    reveal(chain);
    reveal(act_ok);
    let n = acts.len() - 1;
    assert(act_ok(t, acts[n]) && link(t, acts[n], above(t, acts, u, n)));
    assert(u.lay.rsp + 8 == sp_of(t, acts[n])) by { reveal(link); }
    assert(act_ok(t, acts[i]));
    if i < n { assert(acts[n].lay.rsp + 8 <= sp_of(t, acts[i])); }
}

/// Some bytes of it that nothing may write.
proof fn lemma_bytes_same(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int, p: u64, n: nat)
    requires
        starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(), p + n <= u64::MAX, n > 0 ==> p >= sp_of(t, acts[i]),
        forall|x: u64| p <= x < p + n ==> #[trigger] zone(t, acts[i], x) && !in_hole(fun(t, acts[i]).hs@, acts[i].lay, x) && !lent(t, acts[i], x),
    ensures le_bytes(mm, p, n) == le_bytes(b.s0.mem, p, n),
{
    hide(starts);
    hide(wrote);
    hide(in_hole);
    hide(lent);
    assert forall|d: int| 0 <= d < n implies mm[#[trigger] wrap(p + d)] == b.s0.mem[wrap(p + d)] by {
        let x = wrap(p + d);
        assert(zone(t, acts[i], x));
        lemma_kept(t, acts, u, hs, b, stk, mm, i, x);
    }
    lemma_le_same(mm, b.s0.mem, p, n);
}

/// Its frame in the machine's memory.
proof fn lemma_mem_kept(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, mm: Map<u64, u8>, i: int)
    requires starts(t, acts, u, hs, b, stk), wrote(b, mm), 0 <= i < acts.len(),
    ensures act_mem(t, acts[i], mm),
{
    let a = acts[i];
    lemma_zones(t, acts, u, i);
    assert(act_mem(t, a, b.s0.mem)) by { reveal(waits); }
    reveal(act_ok);
    reveal(act_mem);
    if site(t, a).m.pc != OUT {
        assert forall|x: u64| a.lay.rsp <= x < a.lay.rsp + 8 implies #[trigger] zone(t, a, x) && !in_hole(fun(t, a).hs@, a.lay, x) && !lent(t, a, x) by {}
        lemma_bytes_same(t, acts, u, hs, b, stk, mm, i, a.lay.rsp, 8);
    }
    assert forall|j: int| 0 <= j < site(t, a).m.stk@.len() implies {
        let k = #[trigger] site(t, a).m.stk@[j];
        le_bytes(mm, (a.lay.rsp - k.off) as u64, k.n as nat) == tv(t, a, k.t)
    } by {
        let k = site(t, a).m.stk@[j];
        assert(slot_apart(t, a, k));
        lemma_bytes_same(t, acts, u, hs, b, stk, mm, i, (a.lay.rsp - k.off) as u64, k.n as nat);
    }
    assert forall|j: int| 0 <= j < site(t, a).cans@.len() implies mapped(mm, tv(t, a, (#[trigger] site(t, a).cans@[j]).t), site(t, a).cans@[j].n) by {
        assert(mapped(b.s0.mem, tv(t, a, site(t, a).cans@[j].t), site(t, a).cans@[j].n));
        let (z, n) = (tv(t, a, site(t, a).cans@[j].t), site(t, a).cans@[j].n);
        assert forall|x: u64| z <= x < z + n implies #[trigger] mm.dom().contains(x) && crate::eff_abi::full(mm.dom(), x) by {
            assert(b.s0.mem.dom().contains(x));
            crate::eff_abi::lemma_full_sub(b.s0.mem.dom(), mm.dom(), x);
        }
    }
    assert forall|j: int| 0 <= j < site(t, a).kept@.len() implies kept_held(t, a, mm, #[trigger] site(t, a).kept@[j]) by {
        let k = site(t, a).kept@[j];
        assert(kept_apart(t, a, k));
        assert(kept_held(t, a, b.s0.mem, k));
        lemma_kept_same(t, acts, u, hs, b, stk, mm, i, k);
    }
    assert forall|j: int| 0 <= j < site(t, a).bare@.len() implies bare_held(t, a, mm, #[trigger] site(t, a).bare@[j]) by { assert(bare_held(t, a, b.s0.mem, site(t, a).bare@[j])); lemma_bare_held(t, acts, u, hs, b, stk, mm, i, j); }
}

/// Pointers keep their words, and bytes stay what they are.
proof fn lemma_words(b: Bk, v: Vw)
    requires calm(b, v), v.kn == b.kn,
    ensures ptrs_kept(b.kn, b.mem0, b.l0, v.mem, v.l),
{
    assert forall|p: PV, x: nat| #[trigger] ptr_rep(b.kn, b.mem0, b.l0, p, x) implies ptr_rep(b.kn, v.mem, v.l, p, x) by {
        if let Some(Prov::Obj { id, .. }) = p.prov { assert(same_place(b.mem0.objs[id as int], (b.l0.at)(id), v.mem.objs[id as int], (v.l.at)(id))); }
    }
}

/// Chunks keep their meaning when pointers keep their words and the private objects their addresses.
pub proof fn lemma_cks_view(v: Vw, v1: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires
        cks_ok(v, ns, q, cs, bs), v1.kn == v.kn, v1.ob == v.ob, ptrs_kept(v.kn, v.mem, v.l, v1.mem, v1.l),
        forall|i: int| 0 <= i < v.ob.len() && (#[trigger] v.ob[i]) < v.mem.objs.len() ==> v.ob[i] < v1.mem.objs.len() && v1.mem.objs[v.ob[i] as int].addr == v.mem.objs[v.ob[i] as int].addr,
    ensures cks_ok(v1, ns, q, cs, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let c = cs[0];
        let x = bs.take(c.n as int);
        if let CK::Word(t) = c.k {
            let f = |i: int| byte_of(val(ns, q, t), i);
            lemma_bytes_kept(v.kn, v.mem, v.l, v1.mem, v1.l, x, 0, f, f);
        }
        assert(ck_ok(v1, ns, q, c, x));
        lemma_cks_view(v, v1, ns, q, cs.drop_first(), bs.skip(c.n as int));
    }
}

/// A place too.
pub proof fn lemma_pl_view(v: Vw, v1: Vw, ns: Seq<Node>, q: Rho, d: SPl, p: Pl)
    requires
        pl_ok(v, ns, q, d, p), v1.kn == v.kn, v1.ob == v.ob, ptrs_kept(v.kn, v.mem, v.l, v1.mem, v1.l),
        forall|i: int| 0 <= i < v.ob.len() && (#[trigger] v.ob[i]) < v.mem.objs.len() ==> v.ob[i] < v1.mem.objs.len() && v1.mem.objs[v.ob[i] as int].addr == v.mem.objs[v.ob[i] as int].addr,
    ensures pl_ok(v1, ns, q, d, p),
{
}

/// Its private objects are where they were.
proof fn lemma_obs_at(b: Bk, v: Vw, acts: Seq<Act>, i: int)
    requires calm(b, v), b.rest == rest_of(acts), 0 <= i < acts.len(),
    ensures forall|j: int| 0 <= j < acts[i].ob.len() ==> acts[i].ob.contains(acts[i].ob[j]) && (#[trigger] acts[i].ob[j]) < b.mem0.objs.len() && v.mem.objs[acts[i].ob[j] as int] == b.mem0.objs[acts[i].ob[j] as int]
        && b.mem0.objs.len() <= v.mem.objs.len() && private(v.mem, v.l, acts[i].ob[j]),
{
    assert forall|j: int| 0 <= j < acts[i].ob.len() implies b.rest.contains(#[trigger] acts[i].ob[j]) by { assert(acts[i].ob.contains(acts[i].ob[j])); }
}

/// Its activations of MIR, its private objects, and where the result goes.
proof fn lemma_mir_kept(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, v: Vw, stk1: Seq<EFr>, i: int)
    requires
        starts(t, acts, u, hs, b, stk), calm(b, v), v.kn == b.kn, 0 <= i < acts.len(), u.lo < stk1.len(), stk1.take(u.lo as int) == b.low, back_of(stk1, u.lo) == b.back,
    ensures act_mir(t, acts[i], v.kn, v.mem, v.l, stk1), act_dest(t, acts[i], v.kn, v.mem, v.l, back_of(stk1, above(t, acts, u, i).lo)),
{
    let (a, c) = (acts[i], site(t, acts[i]));
    let (v0, v1, ns, q) = (vw(b.kn, b.mem0, b.l0, a), vw(v.kn, v.mem, v.l, a), c.a.ns@, q_of(a.vs));
    lemma_words(b, v);
    lemma_obs_at(b, v, acts, i);
    assert(act_mir(t, a, b.kn, b.mem0, b.l0, stk) && act_dest(t, a, b.kn, b.mem0, b.l0, back_of(stk, above(t, acts, u, i).lo))) by { reveal(waits); }
    lemma_los(t, acts, u, i);
    reveal(act_mir);
    assert(a.lo <= u.lo);
    assert forall|j: int| 0 <= j < u.lo implies #[trigger] stk1[j] == #[trigger] stk[j] by { assert(stk1.take(u.lo as int)[j] == stk.take(u.lo as int)[j]); }
    assert(stk1.take(a.lo as int) =~= stk.take(a.lo as int));
    if let (Some(d), Some(p)) = (c.dest, back_of(stk, above(t, acts, u, i).lo).0) { lemma_pl_view(v0, v1, ns, q, d, p); }
    assert forall|i: int, x: int| 0 <= i < a.lo && 0 <= x < stk1[i].locs.len() implies #[trigger] stk1[i].locs[x] < a.from by { assert(stk1[i] == stk[i]); assert(stk[i].locs[x] < a.from); }
    assert forall|j: int| 0 <= j < c.st.frs@.len() implies a.lo + j < stk1.len() && fr_ok(v1, ns, q, #[trigger] c.st.frs@[j], stk1[a.lo + j]) by {
        let (s, f) = (c.st.frs@[j], stk[a.lo + j]);
        assert(fr_ok(v0, ns, q, s, f));
        assert(b.low[a.lo + j] == f) by { assert(stk1.take(u.lo as int)[a.lo + j] == stk1[a.lo + j]); }
        reveal(crate::ef_seg::lows_live);
        assert forall|n: int| 0 <= n < f.locs.len() implies loc_ok(v1, ns, q, #[trigger] s.locs@[n], f.locs[n]) by {
            assert(loc_ok(v0, ns, q, s.locs@[n], f.locs[n]));
            let id = f.locs[n];
            assert(same_place(b.mem0.objs[id as int], (b.l0.at)(id), v.mem.objs[id as int], (v.l.at)(id)));
        }
        if let (Some(d), Some(p)) = (s.dest, f.dest) { if !s.out { lemma_pl_view(v0, v1, ns, q, d, p); } }
    }
    lemma_owned(v0, v1);
    assert(obs_ok(v1, ns, q, c.st.obs@)) by {
        assert forall|j: int| 0 <= j < c.st.obs@.len() implies private(v1.mem, v1.l, #[trigger] v1.ob[j]) && (c.st.obs@[j].live ==> v1.mem.objs[v1.ob[j] as int].live) && v1.mem.objs[v1.ob[j] as int].align == c.st.obs@[j].al
            && (c.st.obs@[j].live ==> cks_ok(v1, ns, q, c.st.obs@[j].cs@, v1.mem.objs[v1.ob[j] as int].bytes)) by {
            assert(private(v0.mem, v0.l, v0.ob[j]));
            if c.st.obs@[j].live { lemma_cks_view(v0, v1, ns, q, c.st.obs@[j].cs@, v0.mem.objs[v0.ob[j] as int].bytes); }
        }
    }
}

/// The activations of MIR of all that wait are below those of the one that runs.
pub proof fn lemma_los(t: Tab, acts: Seq<Act>, u: Up, i: int)
    requires chain(t, acts, u), 0 <= i < acts.len(),
    ensures acts[i].lo + site(t, acts[i]).st.frs@.len() == above(t, acts, u, i).lo, above(t, acts, u, i).lo <= u.lo,
    decreases acts.len() - i,
{
    assert(act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u, i))) by { reveal(chain); assert(act_ok(t, acts[i])); }
    assert(acts[i].lo + site(t, acts[i]).st.frs@.len() == above(t, acts, u, i).lo) by { reveal(link); }
    if i + 1 < acts.len() { lemma_los(t, acts, u, i + 1); }
}

/// What others may see of its frame.
proof fn lemma_clear_kept(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, v: Vw, i: int)
    requires starts(t, acts, u, hs, b, stk), calm(b, v), reach_up(b, v), v.kn == b.kn, 0 <= i < acts.len(),
    ensures act_clear(t, acts[i], v.mem, v.l),
{
    let a = acts[i];
    lemma_zones(t, acts, u, i);
    assert(act_clear(t, a, b.mem0, b.l0)) by { reveal(waits); }
    reveal(act_clear);
    assert forall|k: nat, x: u64| #[trigger] on_obj(v.mem, v.l, k, x) implies
        (zone(t, a, x) ==> k >= a.from && on_zone(t, a, v.mem, k, x)) && (a.given.contains(x) ==> k >= a.from && (fun(t, a).sees || (k >= a.len && lent(t, a, x)))) && !bared(t, a, x) by {
        if bared(t, a, x) { lemma_bared(t, a, x); }
        if seen(b.mem0, b.l0, k) {
            assert(same_place(b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k)));
            assert(on_obj(b.mem0, b.l0, k, x));
        } else {
            assert(zone(t, a, x) || a.given.contains(x) ==> higher(b, x)) by { reveal(act_ok); }
            assert(zone(t, a, x) || a.given.contains(x) ==> b.q.may.contains((x, true)));
            assert(a.from <= a.len) by { reveal(act_ok); }
            assert(a.len <= b.since) by { reveal(chain); assert(acts[i].len <= acts[acts.len() - 1].len || i == acts.len() - 1); }
            if exists|j: nat| #[trigger] on_obj(b.mem0, b.l0, j, x) && b.mem0.objs[j as int].wr {} else if b.lent.contains(x) {
                if i < acts.len() - 1 { reveal(chain); assert(lent(t, acts[acts.len() - 1], x)); }
            }
        }
    }
}

/// **What a piece does leaves the waiting ones as they were.**
pub proof fn thm_chain(t: Tab, acts: Seq<Act>, u: Up, hs: Seq<Hole>, b: Bk, stk: Seq<EFr>, v: Vw, stk1: Seq<EFr>, mm: Map<u64, u8>)
    requires
        starts(t, acts, u, hs, b, stk), wrote(b, mm), calm(b, v), reach_up(b, v), v.kn == b.kn, u.lo < stk1.len(), stk1.take(u.lo as int) == b.low, back_of(stk1, u.lo) == b.back,
    ensures waits(t, acts, u, v.kn, v.mem, v.l, stk1, mm),
{
    reveal(waits);
    assert forall|i: int| 0 <= i < acts.len() implies {
        let a = #[trigger] acts[i];
        act_mem(t, a, mm) && act_mir(t, a, v.kn, v.mem, v.l, stk1) && act_clear(t, a, v.mem, v.l) && act_dest(t, a, v.kn, v.mem, v.l, back_of(stk1, above(t, acts, u, i).lo))
    } by {
        lemma_mem_kept(t, acts, u, hs, b, stk, mm, i);
        lemma_mir_kept(t, acts, u, hs, b, stk, v, stk1, i);
        lemma_clear_kept(t, acts, u, hs, b, stk, v, i);
    }
}

} // verus!
