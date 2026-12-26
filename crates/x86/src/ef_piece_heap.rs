//! **The four calls of the allocator as leaves of a piece** (docs/x86/calls.md E7): from related memories at the entry of the compiled function, MIR's leaf and
//! the machine's run give related memories, with the block at the address the placement has for the new object. What MIR leaves undefined ends the run.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::ef_al::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
use crate::ef_piece::Mid;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::*;
#[cfg(verus_keep_ghost)]
use crate::ef_re::*;
#[cfg(verus_keep_ghost)]
use crate::ef_run::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, How, Side};
#[cfg(verus_keep_ghost)]
use crate::eff::{io_in, io_of};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
#[cfg(verus_keep_ghost)]
use crate::rt_al::*;
#[cfg(verus_keep_ghost)]
use crate::rt_mid::*;
#[cfg(verus_keep_ghost)]
use crate::rt_more::leads;
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use crate::rt_re::*;
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::state::state_ok;
#[cfg(verus_keep_ghost)]
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
use ctmir::sem_eff::{EEnv, Er, Mem, Uk, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::*;
use ctmir::sem_eff_leaf::{LRes, Leaf};
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The placement has an entry for every object and every mapping so far.
pub open spec fn tally(ch: Ch, mem: Mem) -> bool { ch.ob.len() == mem.objs.len() && ch.mp.len() == mem.maps.len() }

/// The two sides at a leaf are related.
pub open spec fn tied(kn: Known, l: Lie, top: int, a: Mid) -> bool { bound(kn, l, top, a) && l.heap }

/// The same, whether the allocator is set up or not.
pub open spec fn bound(kn: Known, l: Lie, top: int, a: Mid) -> bool {
    mem_rep(kn, a.mem, l, a.s) && whole_objs(a.mem) && low(a.mem, l, top) && tally(a.ch, a.mem) && state_ok(a.s)
}

/// What was the pointer `p` still is.
pub open spec fn ptrs_stay(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie) -> bool { forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l2, p, y) }

/// Two arguments that are the numbers `x` and `y`.
pub open spec fn num_at(vs: Seq<EV>, i: int, x: nat) -> bool { 0 <= i < vs.len() && num_arg(vs[i]) == Ok::<nat, Er>(x) }

pub open spec fn ptr_at(vs: Seq<EV>, i: int, p: PV) -> bool { 0 <= i < vs.len() && ptr_arg(vs[i]) == Ok::<PV, Er>(p) }

/// The placement with the answer to one more request.
pub open spec fn ch_ob(ch: Ch, x: Option<nat>) -> Ch { Ch { ob: ch.ob.push(x), ..ch } }

pub proof fn lemma_ch_ob(w: Side, ch: Ch, x: Option<nat>, io: ctmir::sem_eff::Io)
    ensures ch_le(ch, ch_ob(ch, x)), forall|e: EEnv, sh: Seq<ctmir::sem_heap::BShape>, n: nat, al: nat| #[trigger] follows(w.fx, e, ch_ob(ch, x), io) && sh.len() == ch.ob.len() ==> #[trigger] (e.heap)(sh, n, al) == x,
{
    lemma_prefix_push(ch.ob, x);
    lemma_prefix_refl(ch.mp);
    assert forall|e: EEnv, sh: Seq<ctmir::sem_heap::BShape>, n: nat, al: nat| #[trigger] follows(w.fx, e, ch_ob(ch, x), io) && sh.len() == ch.ob.len() implies #[trigger] (e.heap)(sh, n, al) == x by {
        assert(ch_ob(ch, x).ob[ch.ob.len() as int] == x);
    }
}

/// The run of a leaf without a system call.
proof fn lemma_quiet(w: Side, a: Mid, ch2: Ch, mem2: Mem, g: MState) -> (h: How)
    requires reaches(w.z, a.s, g), ch_le(a.ch, ch2),
    ensures moves(w, a, Mid { ch: ch2, mem: mem2, io: a.io, s: g, k: a.k }, h),
{
    let (tr, n) = choose|tr: Seq<Leak>, n: nat| #[trigger] steps_to(w.z, a.s, g, tr, n);
    let h = How { a: 0, b: n, tr, cs: seq![] };
    assert(leads(w.z, a.s, a.k, g, tr, seq![], n));
    lemma_prefix_refl(a.io);
    assert(io_of(h.cs) =~= seq![]);
    assert(io_in(a.io) + io_of(h.cs) =~= io_in(a.io));
    h
}

/// The allocator's calls are `heap_leaf`.
#[verifier::spinoff_prover]
pub proof fn lemma_is_heap(m: ctmir::mir::MirCrate, e: EEnv, mem: Mem, io: ctmir::sem_eff::Io, l: Leaf, g: Option<ctmir::mir::GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires l is Alloc || l is AllocZ || l is Dealloc || l is Realloc, vs.len() == nargs_of(l),
    ensures leaf(m, e, mem, io, l, g, vs, rt) == heap_leaf(e, mem, io, l, vs),
{
    hide(heap_leaf);
    hide(ptr_leaf);
    hide(int_leaf);
    hide(inhabited);
    hide(cmp_mem);
    hide(ctmir::sem_eff_sys::sys_leaf);
    hide(ctmir::sem_eff_sys::exit_leaf);
}

/// An environment that answers every request with `x`.
pub open spec fn env1(x: Option<nat>) -> EEnv { EEnv { strict: false, heap: |sh: Seq<ctmir::sem_heap::BShape>, n: nat, al: nat| x, ..arbitrary() } }

proof fn lemma_one_more(e: EEnv, mem: Mem, n: nat, al: nat, fill: Seq<AB>, mem2: Mem, p: PV)
    requires heap_alloc(e, mem, n, al, fill) == Ok::<(Mem, PV), Er>((mem2, p)),
    ensures mem2.objs.len() == mem.objs.len() + 1, mem2.maps == mem.maps,
{
}

proof fn lemma_one_more_re(e: EEnv, mem: Mem, q: PV, n: nat, al: nat, n2: nat, mem2: Mem, p: PV)
    requires realloc(e, mem, q, n, al, n2) == Ok::<(Mem, PV), Er>((mem2, p)),
    ensures mem2.objs.len() == mem.objs.len() + 1, mem2.maps == mem.maps,
{
}

/// What `back_ef` says of the two sides after the run.
proof fn lemma_tied(z: crate::mem_run::Fix, lay: Layout, a: Mid, g: MState, kn: Known, l: Lie, mem2: Mem, l2: Lie, top: int, x: nat, b: Mid)
    requires
        back_ef(z, lay, a.s, g, kn, a.mem, l, mem2, l2, top, x), tally(a.ch, a.mem), l.heap, l2.heap, mem2.objs.len() == a.mem.objs.len() + 1, mem2.maps == a.mem.maps,
        b == (Mid { ch: ch_ob(a.ch, answered(g, x)), mem: mem2, io: a.io, s: g, k: a.k }),
    ensures tied(kn, l2, top, b), ptrs_stay(kn, a.mem, l, mem2, l2), restored(lay, a.s, g),
{
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(ptr_rep);
}

/// What a request leaves: `b` related by `l2`, the caller's registers, the result a pointer that rax stands for.
pub open spec fn granted_at(lay: Layout, kn: Known, l: Lie, top: int, a: Mid, b: Mid, l2: Lie, q: PV, bs: Seq<AB>) -> bool {
    &&& tied(kn, l2, top, b) && ptrs_stay(kn, a.mem, l, b.mem, l2) && restored(lay, a.s, b.s)
    &&& bs == enc_pv(q) && ptr_rep(kn, b.mem, l2, q, b.s.gpr[0] as nat) && q.addr <= u64::MAX
}

/// MIR's part of a request.
#[verifier::spinoff_prover]
proof fn lemma_alloc_served(w: Side, a: Mid, b: Mid, h: How, t: Tgt, raw: bool, rt: Ty, n: nat, al: nat, v: Option<nat>, q: PV)
    requires
        moves(w, a, b, h), b.ch == ch_ob(a.ch, v), b.io == a.io, tally(a.ch, a.mem), t.vs.len() == 2, num_at(t.vs, 0, n), num_at(t.vs, 1, al),
        forall|e: EEnv| (#[trigger] e.heap)(mshape(a.mem), n, al) == v ==> heap_alloc(e, a.mem, n, al, if raw { blank(n) } else { crate::ef_realloc::zeros(n) }) == Ok::<(Mem, PV), Er>((b.mem, q)),
    ensures served(w, a, t, if raw { Leaf::Alloc } else { Leaf::AllocZ }, rt, b, enc_pv(q), h),
{
    hide(moves);
    hide(heap_alloc);
    hide(num_arg);
    hide(follows);
    hide(leaf);
    let lf = if raw { Leaf::Alloc } else { Leaf::AllocZ };
    lemma_ch_ob(w, a.ch, v, a.io);
    reveal(served);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) implies leaf(w.m, e, a.mem, a.io, lf, t.g, t.vs, rt) == LRes::Val(b.mem, a.io, enc_pv(q)) by {
        lemma_is_heap(w.m, e, a.mem, a.io, lf, t.g, t.vs, rt);
        assert((e.heap)(mshape(a.mem), n, al) == v);
        assert(heap_alloc(e, a.mem, n, al, if raw { blank(n) } else { crate::ef_realloc::zeros(n) }) == Ok::<(Mem, PV), Er>((b.mem, q)));
    }
}

/// MIR's part of a block given back.
#[verifier::spinoff_prover]
proof fn lemma_dealloc_served(w: Side, a: Mid, b: Mid, h: How, t: Tgt, rt: Ty, q: PV, n: nat, al: nat, id: nat)
    requires
        moves(w, a, b, h), b.mem == kill(a.mem, id), b.io == a.io, t.vs.len() == 3, ptr_at(t.vs, 0, q), num_at(t.vs, 1, n), num_at(t.vs, 2, al),
        some_block(a.mem, q, n, al) == Some(id),
    ensures served(w, a, t, Leaf::Dealloc, rt, b, seq![], h),
{
    hide(moves);
    hide(block_of);
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    hide(some_block);
    reveal(served);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) implies leaf(w.m, e, a.mem, a.io, Leaf::Dealloc, t.g, t.vs, rt) == LRes::Val(b.mem, a.io, seq![]) by {
        lemma_is_heap(w.m, e, a.mem, a.io, Leaf::Dealloc, t.g, t.vs, rt);
        lemma_blocks(e, a.mem, q, n, al);
    }
}

/// MIR's part of a block moved.
#[verifier::spinoff_prover]
proof fn lemma_realloc_served(w: Side, a: Mid, b: Mid, h: How, t: Tgt, rt: Ty, q: PV, n: nat, al: nat, n2: nat, id: nat, v: Option<nat>, p: PV)
    requires
        moves(w, a, b, h), b.ch == ch_ob(a.ch, v), b.io == a.io, tally(a.ch, a.mem), n2 >= 1,
        t.vs.len() == 4, ptr_at(t.vs, 0, q), num_at(t.vs, 1, n), num_at(t.vs, 2, al), num_at(t.vs, 3, n2), some_block(a.mem, q, n, al) == Some(id),
        forall|e: EEnv| block_of(e, a.mem, q, n, al) == Ok::<nat, Er>(id) && (#[trigger] e.heap)(mshape(kill(a.mem, id)), n2, al) == v ==> realloc(e, a.mem, q, n, al, n2) == Ok::<(Mem, PV), Er>((b.mem, p)),
    ensures served(w, a, t, Leaf::Realloc, rt, b, enc_pv(p), h),
{
    hide(moves);
    hide(block_of);
    hide(realloc);
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    hide(some_block);
    lemma_ch_ob(w, a.ch, v, a.io);
    reveal(served);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, b.ch, b.io) implies leaf(w.m, e, a.mem, a.io, Leaf::Realloc, t.g, t.vs, rt) == LRes::Val(b.mem, a.io, enc_pv(p)) by {
        lemma_is_heap(w.m, e, a.mem, a.io, Leaf::Realloc, t.g, t.vs, rt);
        lemma_blocks(e, a.mem, q, n, al);
        assert(mshape(kill(a.mem, id)).len() == a.ch.ob.len());
        assert((e.heap)(mshape(kill(a.mem, id)), n2, al) == v);
    }
}

/// MIR's part where there is no such block.
#[verifier::spinoff_prover]
proof fn lemma_no_block(w: Side, a: Mid, t: Tgt, l: Leaf, rt: Ty, q: PV, n: nat, al: nat, n2: nat)
    requires
        some_block(a.mem, q, n, al) is None, ptr_at(t.vs, 0, q), num_at(t.vs, 1, n), num_at(t.vs, 2, al),
        (l is Dealloc && t.vs.len() == 3) || (l is Realloc && t.vs.len() == 4 && num_at(t.vs, 3, n2) && n2 >= 1),
    ensures undefined(w, a, t, l, rt),
{
    hide(block_of);
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    hide(some_block);
    assert forall|e: EEnv| !e.strict implies #[trigger] leaf(w.m, e, a.mem, a.io, l, t.g, t.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc)) by {
        lemma_is_heap(w.m, e, a.mem, a.io, l, t.g, t.vs, rt);
        lemma_blocks(e, a.mem, q, n, al);
    }
}

/// The defined case.
#[verifier::spinoff_prover]
proof fn lemma_piece_alloc(w: Side, img: Image, tab: ReTab, lay: Layout, a: Mid, sym: u64, y: Option<u64>, kn: Known, l: Lie, top: int, j: nat, t: Tgt, rt: Ty)
    -> (r: (Mid, Lie, PV, Seq<AB>, How))
    requires
        match y { None => al_row(img, tab, sym), Some(y) => ze_row(img, tab, sym, y) }, tally(a.ch, a.mem),
        enters_ef(img, tab, w.z, lay, if y is None { 0 } else { 16 }, a.s, sym, kn, a.mem, l, top), a.s.gpr[7] >= 1, a.s.gpr[6] == pow2(j),
        t.vs.len() == 2, num_at(t.vs, 0, a.s.gpr[7] as nat), num_at(t.vs, 1, a.s.gpr[6] as nat),
    ensures ({
        let (b, l2, q, bs, h) = r;
        served(w, a, t, if y is None { Leaf::Alloc } else { Leaf::AllocZ }, rt, b, bs, h) && granted_at(lay, kn, l, top, a, b, l2, q, bs) && b.io == a.io && b.k == a.k && b.ch.nu == a.ch.nu
        && stirs(kn.recs, true, frame(lay.rsp, if y is None { 0 } else { 16 }), a.s, b.s) && stays(a.mem, l, b.mem, l2) && b.mem != a.mem && crate::ef_ours::grown(kn, a.s.mem, b.s.mem, frame(lay.rsp, if y is None { 0 } else { 16 }), b.s.gpr[0], a.s.gpr[7])
    }),
{
    hide(al_row);
    hide(ze_row);
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(ptr_rep);
    hide(heap_alloc);
    hide(enters_ef);
    hide(back_ef);
    hide(stays);
    hide(num_arg);
    let (n, al) = (a.s.gpr[7] as nat, a.s.gpr[6] as nat);
    let (g, x, mem2, l2) = match y {
        None => thm_alloc_run(img, tab, w.z, lay, a.s, sym, kn, a.mem, l, top, j),
        Some(y) => thm_zeroed_run(img, tab, w.z, lay, a.s, sym, y, kn, a.mem, l, top, j),
    };
    let fill = if y is None { blank(n) } else { crate::ef_realloc::zeros(n) };
    let (v, q) = (answered(g, x), result(g, a.mem, x));
    let e1 = env1(v);
    assert((e1.heap)(mshape(a.mem), n, al) == v);
    assert(heap_alloc(e1, a.mem, n, al, fill) == Ok::<(Mem, PV), Er>((mem2, q)));
    lemma_one_more(e1, a.mem, n, al, fill, mem2, q);
    lemma_addr(e1, a.mem, n, al, fill, mem2, q);
    let b = Mid { ch: ch_ob(a.ch, v), mem: mem2, io: a.io, s: g, k: a.k };
    assert(l.heap && l2.heap && reaches(w.z, a.s, g) && ptr_rep(kn, mem2, l2, q, g.gpr[0] as nat)) by { reveal(back_ef); reveal(enters_ef); lemma_result(kn, a.mem, l, mem2, l2, g, top, x); }
    lemma_tied(w.z, lay, a, g, kn, l, mem2, l2, top, x, b);
    lemma_ch_ob(w, a.ch, v, a.io);
    let h = lemma_quiet(w, a, b.ch, mem2, g);
    lemma_alloc_served(w, a, b, h, t, y is None, rt, n, al, v, q);
    (b, l2, q, enc_pv(q), h)
}

/// The address of a block that MIR handed out is in the address space.
proof fn lemma_addr(e: EEnv, mem: Mem, n: nat, al: nat, fill: Seq<AB>, mem2: Mem, q: PV)
    requires heap_alloc(e, mem, n, al, fill) == Ok::<(Mem, PV), Er>((mem2, q)),
    ensures q.addr <= u64::MAX,
{
}

proof fn lemma_addr_re(e: EEnv, mem: Mem, r: PV, n: nat, al: nat, n2: nat, mem2: Mem, q: PV)
    requires realloc(e, mem, r, n, al, n2) == Ok::<(Mem, PV), Er>((mem2, q)),
    ensures q.addr <= u64::MAX,
{
    hide(heap_alloc);
    if let Ok(id) = block_of(e, mem, r, n, al) {
        let old = mem.objs[id as int].bytes;
        let f = Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un });
        if let Ok((m1, q1)) = heap_alloc(e, kill(mem, id), n2, al, f) { lemma_addr(e, kill(mem, id), n2, al, f, m1, q1); }
    }
}

/// rax stands for the result: null, or the new block.
proof fn lemma_result(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, g: MState, top: int, x: nat)
    requires g.gpr[0] != 0 ==> crate::ef_realloc::given(kn, mem, l, mem2, l2, g, top, x, mem.objs.len(), g.gpr[0]), l.heap, g.gpr[0] == 0 ==> l2 == l,
    ensures ptr_rep(kn, mem2, l2, result(g, mem, x), g.gpr[0] as nat), l2.heap,
{
}

/// MIR leaves the call undefined, whatever the environment.
pub open spec fn undefined(w: Side, a: Mid, t: Tgt, l: Leaf, rt: Ty) -> bool {
    forall|e: EEnv| !e.strict ==> #[trigger] leaf(w.m, e, a.mem, a.io, l, t.g, t.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc))
}

/// A request for no bytes.
proof fn lemma_none_asked(w: Side, a: Mid, t: Tgt, l: Leaf, rt: Ty, al: nat)
    requires l is Alloc || l is AllocZ, t.vs.len() == 2, num_at(t.vs, 0, 0), num_at(t.vs, 1, al),
    ensures undefined(w, a, t, l, rt),
{
    hide(num_arg);
    assert forall|e: EEnv| !e.strict implies #[trigger] leaf(w.m, e, a.mem, a.io, l, t.g, t.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc)) by {
        lemma_is_heap(w.m, e, a.mem, a.io, l, t.g, t.vs, rt);
    }
}

/// **`__rust_alloc`** and **`__rust_alloc_zeroed`** (`y`, where its call returns), asked for `n` bytes at a power of two: undefined for none.
#[verifier::spinoff_prover]
pub proof fn thm_piece_alloc(w: Side, img: Image, tab: ReTab, lay: Layout, a: Mid, sym: u64, y: Option<u64>, kn: Known, l: Lie, top: int, j: nat, t: Tgt, rt: Ty)
    -> (r: Option<(Mid, Lie, PV, Seq<AB>, How)>)
    requires
        match y { None => al_row(img, tab, sym), Some(y) => ze_row(img, tab, sym, y) }, tally(a.ch, a.mem),
        enters_ef(img, tab, w.z, lay, if y is None { 0 } else { 16 }, a.s, sym, kn, a.mem, l, top), a.s.gpr[6] == pow2(j),
        t.vs.len() == 2, num_at(t.vs, 0, a.s.gpr[7] as nat), num_at(t.vs, 1, a.s.gpr[6] as nat),
    ensures ({
        let lf = if y is None { Leaf::Alloc } else { Leaf::AllocZ };
        match r {
            None => undefined(w, a, t, lf, rt),
            Some((b, l2, q, bs, h)) => served(w, a, t, lf, rt, b, bs, h) && granted_at(lay, kn, l, top, a, b, l2, q, bs) && b.io == a.io && b.k == a.k && b.ch.nu == a.ch.nu
                && stirs(kn.recs, true, frame(lay.rsp, if y is None { 0 } else { 16 }), a.s, b.s) && stays(a.mem, l, b.mem, l2) && b.mem != a.mem && crate::ef_ours::grown(kn, a.s.mem, b.s.mem, frame(lay.rsp, if y is None { 0 } else { 16 }), b.s.gpr[0], a.s.gpr[7]),
        }
    }),
{
    hide(al_row);
    hide(ze_row);
    hide(enters_ef);
    hide(granted_at);
    hide(undefined);
    hide(num_arg);
    hide(tally);
    if a.s.gpr[7] == 0 {
        lemma_none_asked(w, a, t, if y is None { Leaf::Alloc } else { Leaf::AllocZ }, rt, a.s.gpr[6] as nat);
        None
    } else { Some(lemma_piece_alloc(w, img, tab, lay, a, sym, y, kn, l, top, j, t, rt)) }
}

/// The block that `q` points to the start of, if there is one of that size and alignment.
pub open spec fn some_block(mem: Mem, q: PV, n: nat, al: nat) -> Option<nat> {
    match block_of(env1(None), mem, q, n, al) { Ok(id) => Some(id), Err(_) => None }
}

proof fn lemma_blocks(e: EEnv, mem: Mem, q: PV, n: nat, al: nat)
    requires !e.strict,
    ensures match some_block(mem, q, n, al) { Some(id) => block_of(e, mem, q, n, al) == Ok::<nat, Er>(id), None => block_of(e, mem, q, n, al) == Err::<nat, Er>(Er::Ub(Uk::Alloc)) },
{
}

/// **`__rust_dealloc`** of the pointer `q`, which its register stands for: undefined, or the block is gone on both sides.
#[verifier::spinoff_prover]
pub proof fn thm_piece_dealloc(w: Side, img: Image, tab: ReTab, lay: Layout, a: Mid, sym: u64, d: bool, kn: Known, l: Lie, top: int, q: PV, t: Tgt, rt: Ty) -> (r: Option<(Mid, How)>)
    requires
        fr_row(img, tab, sym, d), d ==> a.s.gpr[7] == kn.recs, tally(a.ch, a.mem), enters_ef(img, tab, w.z, lay, 0, a.s, sym, kn, a.mem, l, top), ptr_rep(kn, a.mem, l, q, fr_p(d, a.s) as nat),
        t.vs.len() == 3, ptr_at(t.vs, 0, q), num_at(t.vs, 1, fr_n(d, a.s) as nat), num_at(t.vs, 2, fr_a(d, a.s) as nat),
    ensures
        match r {
            None => undefined(w, a, t, Leaf::Dealloc, rt),
            Some((b, h)) => served(w, a, t, Leaf::Dealloc, rt, b, seq![], h) && tied(kn, l, top, b) && ptrs_stay(kn, a.mem, l, b.mem, l) && restored(lay, a.s, b.s)
                && b.io == a.io && b.k == a.k && b.ch.nu == a.ch.nu && stirs(kn.recs, true, frame(lay.rsp, 0), a.s, b.s) && stays(a.mem, l, b.mem, l) && b.mem != a.mem && crate::ef_ours::lasting(kn, a.s.mem, b.s.mem),
        },
{
    hide(fr_row);
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(ptr_rep);
    hide(block_of);
    hide(enters_at);
    hide(stays);
    hide(num_arg);
    hide(ptr_arg);
    hide(crate::ef_realloc::clear);
    let (n, al) = (fr_n(d, a.s) as nat, fr_a(d, a.s) as nat);
    match some_block(a.mem, q, n, al) {
        None => {
            lemma_no_block(w, a, t, Leaf::Dealloc, rt, q, n, al, 0);
            None
        },
        Some(_) => {
            let id = lemma_mir_block(kn, env1(None), a.mem, l, a.s, q, fr_p(d, a.s) as nat, n, al);
            let g = thm_dealloc_run(img, tab, w.z, lay, a.s, sym, d, kn, a.mem, l, top, id);
            let b = Mid { ch: a.ch, mem: kill(a.mem, id), io: a.io, s: g, k: a.k };
            lemma_prefix_refl(a.ch.ob);
            lemma_prefix_refl(a.ch.mp);
            let h = lemma_quiet(w, a, b.ch, b.mem, g);
            lemma_blocks(env1(None), a.mem, q, n, al);
            lemma_dealloc_served(w, a, b, h, t, rt, q, n, al, id);
            Some((b, h))
        },
    }
}

/// **`__rust_realloc`** of the pointer `q` to `n2` bytes, not 0: undefined, or the block has moved on both sides, or is where it was and the result null.
#[verifier::spinoff_prover]
pub proof fn thm_piece_realloc(w: Side, img: Image, tab: ReTab, lay: Layout, a: Mid, sym: u64, y: (u64, u64, u64), kn: Known, l: Lie, top: int, j: nat, q: PV, t: Tgt, rt: Ty)
    -> (r: Option<(Mid, Lie, PV, Seq<AB>, How)>)
    requires
        re_row(img, tab, sym, y), tally(a.ch, a.mem), enters_ef(img, tab, w.z, lay, 48, a.s, sym, kn, a.mem, l, top), ptr_rep(kn, a.mem, l, q, a.s.gpr[7] as nat),
        a.s.gpr[1] >= 1, a.s.gpr[2] == pow2(j),
        t.vs.len() == 4, ptr_at(t.vs, 0, q), num_at(t.vs, 1, a.s.gpr[6] as nat), num_at(t.vs, 2, a.s.gpr[2] as nat), num_at(t.vs, 3, a.s.gpr[1] as nat),
    ensures
        match r {
            None => undefined(w, a, t, Leaf::Realloc, rt),
            Some((b, l2, p, bs, h)) => served(w, a, t, Leaf::Realloc, rt, b, bs, h) && granted_at(lay, kn, l, top, a, b, l2, p, bs) && b.io == a.io && b.k == a.k && b.ch.nu == a.ch.nu
                && stirs(kn.recs, true, frame(lay.rsp, 48), a.s, b.s) && stays(a.mem, l, b.mem, l2) && b.mem != a.mem,
        },
{
    hide(re_row);
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(ptr_rep);
    hide(block_of);
    hide(realloc);
    hide(enters_at);
    hide(back_ef);
    hide(stays);
    hide(num_arg);
    hide(ptr_arg);
    hide(crate::ef_realloc::clear);
    let (n, al, n2) = (a.s.gpr[6] as nat, a.s.gpr[2] as nat, a.s.gpr[1] as nat);
    match some_block(a.mem, q, n, al) {
        None => {
            lemma_no_block(w, a, t, Leaf::Realloc, rt, q, n, al, n2);
            None
        },
        Some(_) => {
            let id = lemma_mir_block(kn, env1(None), a.mem, l, a.s, q, a.s.gpr[7] as nat, n, al);
            let (g, x, mem2, l2) = thm_realloc_run(img, tab, w.z, lay, a.s, sym, y, kn, a.mem, l, top, j, q, id);
            let (v, p, m0) = (answered(g, x), result(g, a.mem, x), kill(a.mem, id));
            let e1 = env1(v);
            assert((e1.heap)(mshape(m0), n2, al) == v);
            lemma_blocks(e1, a.mem, q, n, al);
            lemma_blocks(env1(None), a.mem, q, n, al);
            assert(realloc(e1, a.mem, q, n, al, n2) == Ok::<(Mem, PV), Er>((mem2, p)));
            lemma_one_more_re(e1, a.mem, q, n, al, n2, mem2, p);
            lemma_addr_re(e1, a.mem, q, n, al, n2, mem2, p);
            let b = Mid { ch: ch_ob(a.ch, v), mem: mem2, io: a.io, s: g, k: a.k };
            assert(l.heap && l2.heap && reaches(w.z, a.s, g) && ptr_rep(kn, mem2, l2, p, g.gpr[0] as nat)) by { reveal(back_ef); lemma_result(kn, a.mem, l, mem2, l2, g, top, x); }
            lemma_tied(w.z, lay, a, g, kn, l, mem2, l2, top, x, b);
            lemma_ch_ob(w, a.ch, v, a.io);
            let h = lemma_quiet(w, a, b.ch, mem2, g);
            lemma_realloc_served(w, a, b, h, t, rt, q, n, al, n2, id, v, p);
            Some((b, l2, p, enc_pv(p), h))
        },
    }
}

} // verus!
