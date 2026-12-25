//! **The simulation theorem** (docs/x86/calls.md §2.1). `inv` relates configurations of the MIR semantics to machine states. If from every related pair some
//! steps of both lead to a related pair with the same exchanges made, or to an end both agree on, then the machine makes the exchanges of the MIR
//! run, `whole::fits`, however long either goes on.
//!
//! Where objects lie, and what `mmap` answers, are the lists of `ch`, which each piece makes longer; `limit` is the placement all pieces agree with.
#[cfg(verus_keep_ghost)]
use crate::eff::{call_in, io_in, io_of};
use crate::eff::{Io, MirEnv};
use crate::ef_run::*;
use crate::elf::Image;
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{leads, lemma_leads_goes, lemma_leads_trans};
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::rt_boot::boot_ret;
use crate::rt_boot::Boot;
use crate::eff_abi::Known;
use crate::step::Ctx;
#[cfg(verus_keep_ghost)]
use crate::elf::code_of;
#[cfg(verus_keep_ghost)]
use crate::step::run;
#[cfg(verus_keep_ghost)]
use crate::whole::*;
use ctmir::mir::{InstanceDef, MirCrate};
use ctmir::sem_eff::{Cfg, EEnv, EOut, Er, Mem, St, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run;
use vstd::prelude::*;

verus! {

/// The addresses fixed before the run, and what `compare_bytes` returns.
pub struct Fx { pub glob: spec_fn(nat) -> nat, pub func: spec_fn(InstanceDef) -> nat, pub cmp: spec_fn(Seq<u8>, Seq<u8>) -> nat }

/// What the pieces have settled of the placement: the addresses of the objects by number (the entries of the globals are not read), the
/// kernel's answers to `mmap`, in order, and the numbers that reads of pointers' bytes gave, by memory and place (`EEnv::num`).
pub struct Ch { pub ob: Seq<Option<nat>>, pub mp: Seq<nat>, pub nu: Map<(Mem, PV), Seq<u8>> }

/// `b` settles what `a` does, and maybe more.
pub open spec fn ch_le(a: Ch, b: Ch) -> bool { prefix(a.ob, b.ob) && prefix(a.mp, b.mp) && a.nu.submap_of(b.nu) }

pub proof fn lemma_ch_refl(a: Ch)
    ensures ch_le(a, a),
{
    lemma_prefix_refl(a.ob);
    lemma_prefix_refl(a.mp);
}

pub proof fn lemma_ch_trans(a: Ch, b: Ch, c: Ch)
    requires ch_le(a, b), ch_le(b, c),
    ensures ch_le(a, c),
{
    lemma_prefix_trans(a.ob, b.ob, c.ob);
    lemma_prefix_trans(a.mp, b.mp, c.mp);
    assert forall|k: (Mem, PV)| a.nu.contains_key(k) implies #[trigger] c.nu.contains_key(k) && a.nu[k] == c.nu[k] by { assert(b.nu.contains_key(k)); }
}

pub type EIo = ctmir::sem_eff::Io;

/// Both sides at once: the next system call of the machine is its `k`-th.
pub struct Pt { pub ch: Ch, pub c: Cfg, pub s: MState, pub k: nat }

/// The two runs. `kn`: where the image has the constants, which no run looks at, but what a step of MIR says of the machine's words does (`ef_seg::knows`).
pub struct Side { pub m: MirCrate, pub fx: Fx, pub z: Fix, pub kn: Known }

/// `e` answers the exchanges `io` as they were answered, and places the objects and mappings of `ch` as it does.
pub open spec fn follows(fx: Fx, e: EEnv, ch: Ch, io: EIo) -> bool {
    &&& !e.strict && e.glob == fx.glob && e.func == fx.func && e.cmp == fx.cmp
    &&& forall|sh: Seq<BShape>, n: nat, al: nat| sh.len() < ch.ob.len() ==> #[trigger] (e.heap)(sh, n, al) == ch.ob[sh.len() as int]
    &&& forall|sh: Seq<BShape>, n: nat, al: nat| sh.len() < ch.ob.len() ==> #[trigger] (e.stack)(sh, n, al) == ch.ob[sh.len() as int]
    &&& forall|sh: Seq<(nat, nat)>, n: nat| sh.len() < ch.mp.len() ==> #[trigger] (e.map)(sh, n) == ch.mp[sh.len() as int]
    &&& e.num matches Some(f) && forall|mem: Mem, p: PV| ch.nu.contains_key((mem, p)) ==> #[trigger] f(mem, p) == ch.nu[(mem, p)]
    &&& forall|j: int| 0 <= j < io.len() ==> (e.io)(io.take(j), (#[trigger] io[j]).0) == io[j].1
}

/// How a piece of both runs goes: the MIR steps, the machine's, its trace and system calls.
pub struct How { pub a: nat, pub b: nat, pub tr: Seq<Leak>, pub cs: Seq<(MState, MState)> }

/// The machine goes from `p` to `s1`; the MIR side's exchanges grow from `p`'s to `io1` by those of the system calls made.
pub open spec fn mach(w: Side, p: Pt, s1: MState, io1: EIo, h: How) -> bool {
    leads(w.z, p.s, p.k, s1, h.tr, h.cs, h.b) && prefix(p.c.io, io1) && io_in(io1) == io_in(p.c.io) + io_of(h.cs)
}

/// A piece from `p` to `p1`.
#[verifier::opaque]
pub open spec fn piece(w: Side, p: Pt, p1: Pt, h: How) -> bool {
    &&& h.a >= 1 && h.b >= 1 && mach(w, p, p1.s, p1.c.io, h) && p1.k == p.k + h.cs.len() && ch_le(p.ch, p1.ch)
    &&& forall|e: EEnv| #[trigger] follows(w.fx, e, p1.ch, p1.c.io) ==> adv(w.m, e, p.c, h.a) == St::Go(p1.c)
}

/// All the machine makes from `s1`, its next call the `k`-th, is a program's dying after a panic.
pub open spec fn dies(w: Side, s1: MState, k: nat) -> bool { forall|n: nat| dying(io_of((#[trigger] run(w.z.ctx, w.z.e, s1, w.z.ret, w.z.rsp0, k, n)).calls)) }

/// The end of both runs: undefined behaviour; a panic, after which the machine reports it and exits; or an exit, after which the machine makes no
/// exchange. `s1`: the machine's state then.
#[verifier::opaque]
pub open spec fn ending(w: Side, p: Pt, ch1: Ch, o: EOut, s1: MState, h: How) -> bool {
    &&& h.a >= 1 && ch_le(p.ch, ch1)
    &&& forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, io_out(o)) ==> adv(w.m, e, p.c, h.a) == St::Halt(o)
    &&& match o {
        EOut::Stop(Er::Ub(_), x) => x == p.c.io,
        EOut::Stop(Er::Panic, x) => x == p.c.io && dies(w, p.s, p.k),
        EOut::Exit(x) => mach(w, p, s1, x, h) && forall|n: nat| (#[trigger] run(w.z.ctx, w.z.e, s1, w.z.ret, w.z.rsp0, p.k + h.cs.len(), n)).calls.len() == 0,
        _ => false,
    }
}

pub open spec fn has_piece(w: Side, inv: spec_fn(Pt) -> bool, p: Pt) -> bool { exists|p1: Pt, h: How| inv(p1) && #[trigger] piece(w, p, p1, h) }

pub open spec fn has_end(w: Side, p: Pt) -> bool { exists|ch1: Ch, o: EOut, s1: MState, h: How| #[trigger] ending(w, p, ch1, o, s1, h) }

/// Every related pair goes on or ends.
#[verifier::opaque]
pub open spec fn closed(w: Side, inv: spec_fn(Pt) -> bool) -> bool { forall|p: Pt| #[trigger] inv(p) ==> has_piece(w, inv, p) || has_end(w, p) }

// ---- the chain of pieces ----

/// The pair after `n` pieces, or the last one.
pub open spec fn nth(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat) -> Pt
    decreases n,
{
    if n == 0 { p0 } else {
        let p = nth(w, inv, p0, (n - 1) as nat);
        if has_piece(w, inv, p) { (choose|x: (Pt, How)| inv(x.0) && #[trigger] piece(w, p, x.0, x.1)).0 } else { p }
    }
}

proof fn lemma_nth(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat)
    requires inv(p0),
    ensures
        inv(nth(w, inv, p0, n)),
        has_piece(w, inv, nth(w, inv, p0, n)) ==> exists|h: How| #[trigger] piece(w, nth(w, inv, p0, n), nth(w, inv, p0, n + 1), h),
        !has_piece(w, inv, nth(w, inv, p0, n)) ==> nth(w, inv, p0, n + 1) == nth(w, inv, p0, n),
    decreases n,
{
    if n > 0 { lemma_nth(w, inv, p0, (n - 1) as nat); }
    let p = nth(w, inv, p0, n);
    if n > 0 {
        let q = nth(w, inv, p0, (n - 1) as nat);
        if has_piece(w, inv, q) {
            let (x, h) = choose|p1: Pt, h: How| inv(p1) && #[trigger] piece(w, q, p1, h);
            assert(inv((x, h).0) && piece(w, q, (x, h).0, (x, h).1));
        }
    }
    if has_piece(w, inv, p) {
        let (x, h) = choose|p1: Pt, h: How| inv(p1) && #[trigger] piece(w, p, p1, h);
        assert(inv((x, h).0) && piece(w, p, (x, h).0, (x, h).1));
        let y = choose|x: (Pt, How)| inv(x.0) && #[trigger] piece(w, p, x.0, x.1);
        assert(piece(w, p, nth(w, inv, p0, n + 1), y.1));
    }
}

/// The placement after `n` pieces, with the end's if the chain has ended there.
pub open spec fn chs(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat) -> Ch {
    let p = nth(w, inv, p0, n);
    if has_piece(w, inv, p) { p.ch } else { (choose|x: (Ch, EOut, MState, How)| #[trigger] ending(w, p, x.0, x.1, x.2, x.3)).0 }
}

proof fn lemma_end(w: Side, p: Pt)
    requires has_end(w, p),
    ensures ({
        let x = choose|x: (Ch, EOut, MState, How)| #[trigger] ending(w, p, x.0, x.1, x.2, x.3);
        ending(w, p, x.0, x.1, x.2, x.3)
    }),
{
    let (a, b, c, d) = choose|ch1: Ch, o: EOut, s1: MState, h: How| #[trigger] ending(w, p, ch1, o, s1, h);
    let y = (a, b, c, d);
    assert(ending(w, p, y.0, y.1, y.2, y.3));
}

proof fn lemma_chs_step(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat)
    requires inv(p0), closed(w, inv),
    ensures ch_le(nth(w, inv, p0, n).ch, chs(w, inv, p0, n)), ch_le(chs(w, inv, p0, n), chs(w, inv, p0, n + 1)),
{
    reveal(piece);
    reveal(ending);
    reveal(closed);
    lemma_nth(w, inv, p0, n);
    lemma_nth(w, inv, p0, n + 1);
    let (p, p1) = (nth(w, inv, p0, n), nth(w, inv, p0, n + 1));
    lemma_ch_refl(p.ch);
    if has_piece(w, inv, p) {
        let h = choose|h: How| #[trigger] piece(w, p, p1, h);
        lemma_ch_refl(p1.ch);
        if !has_piece(w, inv, p1) { lemma_end(w, p1); }
        lemma_ch_trans(p.ch, p1.ch, chs(w, inv, p0, n + 1));
    } else {
        lemma_end(w, p);
        lemma_ch_refl(chs(w, inv, p0, n));
    }
}

proof fn lemma_chs(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, i: nat, j: nat)
    requires inv(p0), closed(w, inv), i <= j,
    ensures ch_le(chs(w, inv, p0, i), chs(w, inv, p0, j)),
    decreases j - i,
{
    if i == j { lemma_ch_refl(chs(w, inv, p0, i)); } else {
        lemma_chs_step(w, inv, p0, i);
        lemma_chs(w, inv, p0, i + 1, j);
        lemma_ch_trans(chs(w, inv, p0, i), chs(w, inv, p0, i + 1), chs(w, inv, p0, j));
    }
}

/// The address of object `id`: where the pieces put it.
pub open spec fn limit(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, id: nat) -> Option<nat> {
    if exists|n: nat| id < (#[trigger] chs(w, inv, p0, n)).ob.len() { chs(w, inv, p0, choose|n: nat| id < (#[trigger] chs(w, inv, p0, n)).ob.len()).ob[id as int] } else { None }
}

/// The answer to the `id`-th `mmap` in the pieces.
pub open spec fn limit_mp(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, id: nat) -> nat {
    if exists|n: nat| id < (#[trigger] chs(w, inv, p0, n)).mp.len() { chs(w, inv, p0, choose|n: nat| id < (#[trigger] chs(w, inv, p0, n)).mp.len()).mp[id as int] } else { 0 }
}

/// The numbers of a read that some piece settled.
pub open spec fn limit_nu(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, k: (Mem, PV)) -> Seq<u8> {
    if exists|n: nat| (#[trigger] chs(w, inv, p0, n)).nu.contains_key(k) { chs(w, inv, p0, choose|n: nat| (#[trigger] chs(w, inv, p0, n)).nu.contains_key(k)).nu[k] } else { seq![] }
}

/// The settled parts agree, whichever goes further.
proof fn lemma_chs_two(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat, k: nat)
    requires inv(p0), closed(w, inv),
    ensures ch_le(chs(w, inv, p0, n), chs(w, inv, p0, k)) || ch_le(chs(w, inv, p0, k), chs(w, inv, p0, n)),
{
    if k <= n { lemma_chs(w, inv, p0, k, n); } else { lemma_chs(w, inv, p0, n, k); }
}

proof fn lemma_same_at<T>(a: Seq<T>, b: Seq<T>, i: int)
    requires prefix(a, b) || prefix(b, a), 0 <= i < a.len(), i < b.len(),
    ensures a[i] == b[i],
{
    if prefix(a, b) { assert(b.take(a.len() as int)[i] == a[i]); } else { assert(a.take(b.len() as int)[i] == b[i]); }
}

proof fn lemma_limit(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat, id: nat)
    requires inv(p0), closed(w, inv),
    ensures
        id < chs(w, inv, p0, n).ob.len() ==> limit(w, inv, p0, id) == chs(w, inv, p0, n).ob[id as int],
        id < chs(w, inv, p0, n).mp.len() ==> limit_mp(w, inv, p0, id) == chs(w, inv, p0, n).mp[id as int],
{
    let a = chs(w, inv, p0, n);
    if id < a.ob.len() {
        let k = choose|n: nat| id < (#[trigger] chs(w, inv, p0, n)).ob.len();
        lemma_chs_two(w, inv, p0, n, k);
        lemma_same_at(a.ob, chs(w, inv, p0, k).ob, id as int);
    }
    if id < a.mp.len() {
        let k = choose|n: nat| id < (#[trigger] chs(w, inv, p0, n)).mp.len();
        lemma_chs_two(w, inv, p0, n, k);
        lemma_same_at(a.mp, chs(w, inv, p0, k).mp, id as int);
    }
}

proof fn lemma_limit_nu(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat, key: (Mem, PV))
    requires inv(p0), closed(w, inv), chs(w, inv, p0, n).nu.contains_key(key),
    ensures limit_nu(w, inv, p0, key) == chs(w, inv, p0, n).nu[key],
{
    let k = choose|n: nat| (#[trigger] chs(w, inv, p0, n)).nu.contains_key(key);
    lemma_chs_two(w, inv, p0, n, k);
}

/// The objects lie as the pieces put them.
pub open spec fn places(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt) -> Places {
    Places {
        heap: |sh: Seq<BShape>, n: nat, al: nat| limit(w, inv, p0, sh.len()), stack: |sh: Seq<BShape>, n: nat, al: nat| limit(w, inv, p0, sh.len()),
        map: |sh: Seq<(nat, nat)>, n: nat| limit_mp(w, inv, p0, sh.len()), glob: w.fx.glob, func: w.fx.func, cmp: w.fx.cmp,
        num: |mem: Mem, p: PV| limit_nu(w, inv, p0, (mem, p)),
    }
}

// ---- the exchanges ----

pub proof fn lemma_io_cat(a: Seq<(MState, MState)>, b: Seq<(MState, MState)>)
    ensures io_of(a + b) == io_of(a) + io_of(b),
    decreases b.len(),
{
    hide(crate::sys::io_abs);
    if b.len() == 0 { assert(a + b =~= a); assert(io_of(a) + io_of(b) =~= io_of(a)); } else {
        let d = b.drop_last();
        lemma_io_cat(a, d);
        assert((a + b).drop_last() =~= a + d);
        assert((a + b).last() == b.last());
        if let Some(x) = crate::sys::io_abs(b.last().0, b.last().1) { assert(io_of(a) + io_of(d).push(x) =~= (io_of(a) + io_of(d)).push(x)); }
    }
}

proof fn lemma_in_prefix(a: EIo, b: EIo)
    requires prefix(a, b),
    ensures prefix(io_in(a), io_in(b)),
{
    assert(io_in(b).take(a.len() as int) =~= io_in(a)) by { assert forall|i: int| 0 <= i < a.len() implies io_in(b)[i] == io_in(a)[i] by { assert(b.take(a.len() as int)[i] == a[i]); } }
}

/// What a placement and answers that extend `ch` and `io` follow.
pub proof fn lemma_follows_less(fx: Fx, e: EEnv, ch: Ch, io: EIo, ch2: Ch, io2: EIo)
    requires follows(fx, e, ch2, io2), ch_le(ch, ch2), prefix(io, io2),
    ensures follows(fx, e, ch, io),
{
    assert forall|sh: Seq<BShape>, n: nat, al: nat| sh.len() < ch.ob.len() implies #[trigger] (e.heap)(sh, n, al) == ch.ob[sh.len() as int] by { assert(ch2.ob.take(ch.ob.len() as int)[sh.len() as int] == ch.ob[sh.len() as int]); }
    assert forall|sh: Seq<BShape>, n: nat, al: nat| sh.len() < ch.ob.len() implies #[trigger] (e.stack)(sh, n, al) == ch.ob[sh.len() as int] by { assert(ch2.ob.take(ch.ob.len() as int)[sh.len() as int] == ch.ob[sh.len() as int]); }
    assert forall|sh: Seq<(nat, nat)>, n: nat| sh.len() < ch.mp.len() implies #[trigger] (e.map)(sh, n) == ch.mp[sh.len() as int] by { assert(ch2.mp.take(ch.mp.len() as int)[sh.len() as int] == ch.mp[sh.len() as int]); }
    assert forall|j: int| 0 <= j < io.len() implies (e.io)(io.take(j), (#[trigger] io[j]).0) == io[j].1 by {
        assert(io2.take(io.len() as int)[j] == io[j]);
        assert(io2[j] == io[j]);
        assert(io2.take(j) =~= io.take(j));
    }
}

/// The machine's exchanges by steps, from `p0`.
#[verifier::opaque]
pub open spec fn mio(w: Side, p0: Pt) -> MachIo { |n: nat| io_of(run(w.z.ctx, w.z.e, p0.s, w.z.ret, w.z.rsp0, p0.k, n).calls) }

pub proof fn lemma_run_more(w: Side, s: MState, k: nat, n: nat, m: nat)
    requires n <= m,
    ensures prefix(io_of(run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n).calls), io_of(run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, m).calls)),
{
    lemma_more(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n, (m - n) as nat);
    lemma_io_prefix(run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n).calls, run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, n + (m - n) as nat).calls);
}

/// From `p0` to `p`, by `h`: like `piece`, but for any number of steps.
#[verifier::opaque]
pub open spec fn come(w: Side, p0: Pt, p: Pt, h: How) -> bool {
    &&& leads(w.z, p0.s, p0.k, p.s, h.tr, h.cs, h.b) && p.k == p0.k + h.cs.len() && io_in(p.c.io) == io_of(h.cs) && ch_le(p0.ch, p.ch)
    &&& forall|e: EEnv| #[trigger] follows(w.fx, e, p.ch, p.c.io) ==> adv(w.m, e, p0.c, h.a) == St::Go(p.c)
}

pub proof fn lemma_come_step(w: Side, p0: Pt, p: Pt, p1: Pt, h: How, g: How)
    requires come(w, p0, p, h), piece(w, p, p1, g),
    ensures come(w, p0, p1, How { a: h.a + g.a, b: h.b + g.b, tr: h.tr + g.tr, cs: h.cs + g.cs }),
{
    reveal(come);
    reveal(piece);
    let r = How { a: h.a + g.a, b: h.b + g.b, tr: h.tr + g.tr, cs: h.cs + g.cs };
    lemma_leads_trans(w.z, p0.s, p0.k, p.s, h.tr, h.cs, h.b, p1.s, g.tr, g.cs, g.b);
    lemma_io_cat(h.cs, g.cs);
    lemma_ch_trans(p0.ch, p.ch, p1.ch);
    assert forall|e: EEnv| #[trigger] follows(w.fx, e, p1.ch, p1.c.io) implies adv(w.m, e, p0.c, r.a) == St::Go(p1.c) by {
        lemma_follows_less(w.fx, e, p.ch, p.c.io, p1.ch, p1.c.io);
        lemma_adv_add(w.m, e, p0.c, h.a, g.a);
    }
}

/// No piece.
pub proof fn lemma_come_none(w: Side, p0: Pt)
    requires p0.c.io.len() == 0,
    ensures come(w, p0, p0, How { a: 0, b: 0, tr: seq![], cs: seq![] }),
{
    reveal(come);
    crate::mem_run::lemma_goes_refl(w.z, p0.s);
    lemma_leads_goes(w.z, w.z, p0.s, p0.k, p0.s, seq![], 0);
    lemma_ch_refl(p0.ch);
    reveal(adv);
    assert(io_in(p0.c.io) =~= io_of(seq![]));
}

/// The first `n` pieces are pieces.
pub open spec fn going(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat) -> bool { forall|i: nat| i < n ==> has_piece(w, inv, #[trigger] nth(w, inv, p0, i)) }

proof fn lemma_come(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat) -> (h: How)
    requires inv(p0), going(w, inv, p0, n), p0.c.io.len() == 0,
    ensures come(w, p0, nth(w, inv, p0, n), h), h.a >= n, h.b >= n,
    decreases n,
{
    if n == 0 {
        lemma_come_none(w, p0);
        How { a: 0, b: 0, tr: seq![], cs: seq![] }
    } else {
        let k = (n - 1) as nat;
        let h = lemma_come(w, inv, p0, k);
        assert(has_piece(w, inv, nth(w, inv, p0, k)));
        lemma_nth(w, inv, p0, k);
        let g = choose|g: How| #[trigger] piece(w, nth(w, inv, p0, k), nth(w, inv, p0, k + 1), g);
        assert(g.a >= 1 && g.b >= 1) by { reveal(piece); }
        lemma_come_step(w, p0, nth(w, inv, p0, k), nth(w, inv, p0, n), h, g);
        How { a: h.a + g.a, b: h.b + g.b, tr: h.tr + g.tr, cs: h.cs + g.cs }
    }
}

/// No steps make no calls.
proof fn lemma_run_none(w: Side, s: MState, k: nat)
    ensures run(w.z.ctx, w.z.e, s, w.z.ret, w.z.rsp0, k, 0).calls.len() == 0,
{
    hide(crate::step::step);
}

/// What the machine has exchanged once it has come to `p`, and after.
proof fn lemma_mio(w: Side, p0: Pt, p: Pt, tr: Seq<Leak>, cs: Seq<(MState, MState)>, b: nat, n: nat)
    requires leads(w.z, p0.s, p0.k, p.s, tr, cs, b), p.k == p0.k + cs.len(),
    ensures mio(w, p0)(n + b) == io_of(cs) + io_of(run(w.z.ctx, w.z.e, p.s, w.z.ret, w.z.rsp0, p.k, n).calls),
{
    hide(run);
    let r = run(w.z.ctx, w.z.e, p.s, w.z.ret, w.z.rsp0, p.k, n).calls;
    assert(run(w.z.ctx, w.z.e, p0.s, w.z.ret, w.z.rsp0, p0.k, n + b).calls == cs + r) by { reveal(leads); }
    assert(mio(w, p0)(n + b) == io_of(cs + r)) by { reveal(mio); }
    lemma_io_cat(cs, r);
}

proof fn lemma_mio_at(w: Side, p0: Pt, p: Pt, tr: Seq<Leak>, cs: Seq<(MState, MState)>, b: nat)
    requires leads(w.z, p0.s, p0.k, p.s, tr, cs, b), p.k == p0.k + cs.len(),
    ensures mio(w, p0)(b) == io_of(cs),
{
    lemma_mio(w, p0, p, tr, cs, b, 0);
    let r = run(w.z.ctx, w.z.e, p.s, w.z.ret, w.z.rsp0, p.k, 0);
    lemma_run_none(w, p.s, p.k);
    assert(io_of(cs) + io_of(r.calls) =~= io_of(cs));
}

// ---- the environment of the whole run ----

/// `env_of(me, places)` follows any stretch of the chain whose exchanges the machine has made.
proof fn lemma_env(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, me: MirEnv, n: nat, ch: Ch, io: EIo, b: nat)
    requires inv(p0), closed(w, inv), answers(mio(w, p0), me), ch_le(ch, chs(w, inv, p0, n)), io_in(io) == mio(w, p0)(b),
    ensures follows(w.fx, env_of(me, places(w, inv, p0)), ch, io),
{
    let e = env_of(me, places(w, inv, p0));
    let all = chs(w, inv, p0, n);
    assert forall|sh: Seq<BShape>, k: nat, al: nat| sh.len() < ch.ob.len() implies #[trigger] (e.heap)(sh, k, al) == ch.ob[sh.len() as int] by {
        lemma_limit(w, inv, p0, n, sh.len());
        assert(all.ob.take(ch.ob.len() as int)[sh.len() as int] == ch.ob[sh.len() as int]);
    }
    assert forall|sh: Seq<BShape>, k: nat, al: nat| sh.len() < ch.ob.len() implies #[trigger] (e.stack)(sh, k, al) == ch.ob[sh.len() as int] by {
        lemma_limit(w, inv, p0, n, sh.len());
        assert(all.ob.take(ch.ob.len() as int)[sh.len() as int] == ch.ob[sh.len() as int]);
    }
    assert forall|sh: Seq<(nat, nat)>, k: nat| sh.len() < ch.mp.len() implies #[trigger] (e.map)(sh, k) == ch.mp[sh.len() as int] by {
        lemma_limit(w, inv, p0, n, sh.len());
        assert(all.mp.take(ch.mp.len() as int)[sh.len() as int] == ch.mp[sh.len() as int]);
    }
    assert forall|mem: Mem, p: PV| ch.nu.contains_key((mem, p)) implies #[trigger] (e.num->Some_0)(mem, p) == ch.nu[(mem, p)] by { lemma_limit_nu(w, inv, p0, n, (mem, p)); }
    let f = mio(w, p0);
    assert forall|j: int| 0 <= j < io.len() implies (e.io)(io.take(j), (#[trigger] io[j]).0) == io[j].1 by {
        assert(f(b)[j] == io_in(io)[j]);
        assert(me(f(b).take(j), f(b)[j].0) == f(b)[j].1);
        assert(io_in(io.take(j)) =~= f(b).take(j));
    }
}

/// `n` pieces are pieces, or the chain ends at one before.
proof fn lemma_going(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, n: nat) -> (j: nat)
    ensures j <= n, going(w, inv, p0, j), j < n ==> !has_piece(w, inv, nth(w, inv, p0, j)),
    decreases n,
{
    if n == 0 { 0 } else {
        let j = lemma_going(w, inv, p0, (n - 1) as nat);
        if j < n - 1 || !has_piece(w, inv, nth(w, inv, p0, j)) { j } else {
            assert forall|i: nat| i < n implies has_piece(w, inv, #[trigger] nth(w, inv, p0, i)) by {}
            n
        }
    }
}

// ---- both directions ----

/// The MIR run of `a` steps from `p0`, and what the machine has made by then.
proof fn lemma_at_piece(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, me: MirEnv, j: nat) -> (h: How)
    requires inv(p0), closed(w, inv), going(w, inv, p0, j), p0.c.io.len() == 0, answers(mio(w, p0), me),
    ensures ({
        let (p, e) = (nth(w, inv, p0, j), env_of(me, places(w, inv, p0)));
        &&& come(w, p0, p, h) && h.a >= j && h.b >= j
        &&& mio(w, p0)(h.b) == io_in(p.c.io) && adv(w.m, e, p0.c, h.a) == St::Go(p.c)
    }),
{
    reveal(come);
    let h = lemma_come(w, inv, p0, j);
    let p = nth(w, inv, p0, j);
    lemma_mio_at(w, p0, p, h.tr, h.cs, h.b);
    lemma_chs_step(w, inv, p0, j);
    lemma_env(w, inv, p0, me, j, p.ch, p.c.io, h.b);
    h
}

/// An exit after `p`: what the machine has made then, and for ever.
proof fn lemma_exit_mio(w: Side, p0: Pt, p: Pt, h: How, r: (Ch, EOut, MState, How))
    requires come(w, p0, p, h), ending(w, p, r.0, r.1, r.2, r.3), r.1 is Exit,
    ensures forall|n: nat| n >= h.b + r.3.b ==> #[trigger] mio(w, p0)(n) == io_in(io_out(r.1)),
{
    hide(run);
    reveal(come);
    reveal(ending);
    let (g, b) = (r.3, h.b + r.3.b);
    lemma_leads_trans(w.z, p0.s, p0.k, p.s, h.tr, h.cs, h.b, r.2, g.tr, g.cs, g.b);
    let p1 = Pt { s: r.2, k: p.k + g.cs.len(), ..p };
    lemma_io_cat(h.cs, g.cs);
    assert forall|n: nat| n >= b implies #[trigger] mio(w, p0)(n) == io_in(io_out(r.1)) by {
        let d = (n - b) as nat;
        lemma_mio(w, p0, p1, h.tr + g.tr, h.cs + g.cs, b, d);
        let x = run(w.z.ctx, w.z.e, r.2, w.z.ret, w.z.rsp0, p.k + g.cs.len(), d);
        assert(x.calls.len() == 0);
        assert(io_of(x.calls).len() == 0);
        assert(io_of(h.cs + g.cs) + io_of(x.calls) =~= io_of(h.cs + g.cs));
    }
}

/// The MIR half of `ending`.
pub open spec fn follows_adv(w: Side, p: Pt, ch1: Ch, o: EOut, g: How) -> bool {
    forall|e: EEnv| #[trigger] follows(w.fx, e, ch1, io_out(o)) ==> adv(w.m, e, p.c, g.a) == St::Halt(o)
}

/// The end is level with the machine.
proof fn lemma_level_end(w: Side, p0: Pt, p: Pt, h: How, r: (Ch, EOut, MState, How))
    requires come(w, p0, p, h), mio(w, p0)(h.b) == io_in(p.c.io), ending(w, p, r.0, r.1, r.2, r.3),
    ensures !(r.1 is Fuel), level(mio(w, p0), r.1, if r.1 is Exit { h.b + r.3.b } else { h.b }),
{
    reveal(level);
    reveal(ending);
    if r.1 matches EOut::Stop(Er::Panic, _) { lemma_panic_mio(w, p0, p, h); }
    if r.1 is Exit { lemma_exit_mio(w, p0, p, h, r); assert(io_in(io_out(r.1)) == mio(w, p0)((h.b + r.3.b) as nat)); }
}

/// The end at piece `j`: the MIR run's end after `h.a + r.3.a` steps, the machine at its step `r.4`.
proof fn lemma_at_end(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, me: MirEnv, j: nat, h: How) -> (r: (Ch, EOut, MState, How, nat))
    requires
        inv(p0), closed(w, inv), going(w, inv, p0, j), !has_piece(w, inv, nth(w, inv, p0, j)), answers(mio(w, p0), me),
        come(w, p0, nth(w, inv, p0, j), h), mio(w, p0)(h.b) == io_in(nth(w, inv, p0, j).c.io),
        adv(w.m, env_of(me, places(w, inv, p0)), p0.c, h.a) == St::Go(nth(w, inv, p0, j).c),
    ensures !(r.1 is Fuel) && level(mio(w, p0), r.1, r.4) && adv(w.m, env_of(me, places(w, inv, p0)), p0.c, h.a + r.3.a) == St::Halt(r.1),
{
    let (p, e, f) = (nth(w, inv, p0, j), env_of(me, places(w, inv, p0)), mio(w, p0));
    lemma_nth(w, inv, p0, j);
    assert(has_end(w, p)) by { reveal(closed); }
    lemma_end(w, p);
    let r = choose|x: (Ch, EOut, MState, How)| #[trigger] ending(w, p, x.0, x.1, x.2, x.3);
    let g = r.3;
    lemma_ch_refl(r.0);
    let k = if r.1 is Exit { h.b + g.b } else { h.b };
    lemma_level_end(w, p0, p, h, r);
    assert(follows_adv(w, p, r.0, r.1, g)) by { reveal(ending); }
    assert(io_in(io_out(r.1)) == f(k)) by { reveal(level); }
    lemma_env(w, inv, p0, me, j, r.0, io_out(r.1), k);
    lemma_adv_add(w.m, e, p0.c, h.a, g.a);
    (r.0, r.1, r.2, r.3, k)
}

/// Functions lie where `whole::honest` wants them.
pub open spec fn honest_fx(fx: Fx) -> bool { forall|i: InstanceDef| 0 < #[trigger] (fx.func)(i) < 0x1_0000_0000_0000_0000 }

/// What the MIR side of `p0` is: every environment that begins as `p0` says runs `out` as from `p0.c`.
pub open spec fn begins(w: Side, p0: Pt, out: spec_fn(EEnv, nat) -> EOut) -> bool {
    p0.c.io.len() == 0 && forall|e: EEnv, n: nat| follows(w.fx, e, p0.ch, seq![]) ==> #[trigger] out(e, n) == sem_eff_run::run(w.m, e, p0.c, n)
}

/// No run that the pieces describe ends in anything else.
pub open spec fn fine(o: EOut) -> bool { match o { EOut::Exit(_) | EOut::Fuel(_) | EOut::Stop(Er::Ub(_), _) | EOut::Stop(Er::Panic, _) => true, _ => false } }

/// More steps, more exchanges.
#[verifier::opaque]
pub open spec fn grows(f: MachIo) -> bool { forall|a: nat, b: nat| a <= b ==> prefix(#[trigger] f(a), #[trigger] f(b)) }

proof fn lemma_grows(w: Side, p0: Pt)
    ensures grows(mio(w, p0)),
{
    hide(run);
    reveal(mio);
    reveal(grows);
    assert forall|a: nat, b: nat| a <= b implies prefix(#[trigger] mio(w, p0)(a), #[trigger] mio(w, p0)(b)) by { lemma_run_more(w, p0.s, p0.k, a, b); }
}

/// The run `f` from step `k` on is `x` and then a program's dying.
pub open spec fn dying_from(f: MachIo, x: Io, k: nat) -> bool { forall|n: nat| n >= k ==> prefix(x, #[trigger] f(n)) && dying(f(n).skip(x.len() as int)) }

/// By its `k`-th step the machine has made what the MIR run `o` makes; after an exit it makes no more, after a panic only what `dying` allows.
#[verifier::opaque]
pub open spec fn level(f: MachIo, o: EOut, k: nat) -> bool {
    &&& fine(o) && f(k) == io_in(io_out(o)) && (o is Exit ==> forall|n: nat| n >= k ==> #[trigger] f(n) == io_in(io_out(o)))
    &&& o matches EOut::Stop(Er::Panic, x) ==> dying_from(f, io_in(x), k)
}

proof fn lemma_split_at(x: Io, y: Io)
    ensures prefix(x, x + y), (x + y).skip(x.len() as int) == y,
{
    assert((x + y).take(x.len() as int) =~= x);
    assert((x + y).skip(x.len() as int) =~= y);
}

/// The machine at its step `n`, `h.b` steps or more after `p0`.
#[verifier::spinoff_prover]
proof fn lemma_panic_at(w: Side, p0: Pt, p: Pt, h: How, n: nat)
    requires come(w, p0, p, h), dies(w, p.s, p.k), n >= h.b,
    ensures exists|y: Io| dying(y) && #[trigger] (io_in(p.c.io) + y) == mio(w, p0)(n),
{
    hide(run);
    hide(dying);
    reveal(come);
    let d = (n - h.b) as nat;
    lemma_mio(w, p0, p, h.tr, h.cs, h.b, d);
    let y = io_of(run(w.z.ctx, w.z.e, p.s, w.z.ret, w.z.rsp0, p.k, d).calls);
    assert(io_in(p.c.io) + y == mio(w, p0)(n));
}

/// A panic after `p`: what the machine makes from then on.
#[verifier::spinoff_prover]
proof fn lemma_panic_mio(w: Side, p0: Pt, p: Pt, h: How)
    requires come(w, p0, p, h), dies(w, p.s, p.k),
    ensures dying_from(mio(w, p0), io_in(p.c.io), h.b),
{
    hide(dying);
    hide(dies);
    let (f, x) = (mio(w, p0), io_in(p.c.io));
    assert forall|n: nat| n >= h.b implies prefix(x, #[trigger] f(n)) && dying(f(n).skip(x.len() as int)) by {
        lemma_panic_at(w, p0, p, h, n);
        let y = choose|y: Io| dying(y) && #[trigger] (x + y) == f(n);
        lemma_split_at(x, y);
    }
}

proof fn lemma_allowed_of(f: MachIo, o: EOut, k: nat, n: nat)
    requires grows(f), level(f, o, k), n <= k || !(o is Fuel),
    ensures allowed(o, f(n)),
{
    reveal(grows);
    reveal(level);
    let (a, b) = if n <= k { (n, k) } else { (k, n) };
    assert(prefix(f(a), f(b)));
    if o is Exit && n > k { lemma_prefix_refl(f(n)); }
}

/// A run `o` that has made less than `o1`.
proof fn lemma_made_of(f: MachIo, o: EOut, o1: EOut, k: nat)
    requires fine(o), prefix(io_out(o), io_out(o1)), level(f, o1, k),
    ensures made(f, o),
{
    reveal(level);
    lemma_in_prefix(io_out(o), io_out(o1));
    assert(prefix(io_in(io_out(o)), f(k)));
}

/// The MIR run stands at the end of `a` steps where the machine stands at the end of `k`: `n` pieces on, or at the end of both.
#[verifier::opaque]
pub open spec fn even(w: Side, p0: Pt, e: EEnv, n: nat, a: nat, k: nat) -> bool {
    let o = sem_eff_run::run(w.m, e, p0.c, a);
    level(mio(w, p0), o, k) && (o is Fuel ==> a >= n && k >= n)
}

proof fn lemma_level_of(f: MachIo, o: EOut, k: nat)
    requires o is Fuel, f(k) == io_in(io_out(o)),
    ensures level(f, o, k),
{
    reveal(level);
}

/// After `n` pieces, or at the end.
proof fn lemma_even(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, me: MirEnv, n: nat) -> (r: (nat, nat))
    requires inv(p0), closed(w, inv), p0.c.io.len() == 0, answers(mio(w, p0), me),
    ensures even(w, p0, env_of(me, places(w, inv, p0)), n, r.0, r.1),
{
    hide(sem_eff_run::run);
    reveal(even);
    let e = env_of(me, places(w, inv, p0));
    let j = lemma_going(w, inv, p0, n);
    let h = lemma_at_piece(w, inv, p0, me, j);
    if j == n {
        lemma_adv_run(w.m, e, p0.c, h.a);
        lemma_level_of(mio(w, p0), sem_eff_run::run(w.m, e, p0.c, h.a), h.b);
        (h.a, h.b)
    } else {
        let r = lemma_at_end(w, inv, p0, me, j, h);
        lemma_adv_run(w.m, e, p0.c, h.a + r.3.a);
        (h.a + r.3.a, r.4)
    }
}

/// A run of more steps goes on from one that ran out, and is the same otherwise.
proof fn lemma_fuel(m: MirCrate, e: EEnv, c: Cfg, a: nat, b: nat)
    requires a <= b,
    ensures ({
        let (x, y) = (sem_eff_run::run(m, e, c, a), sem_eff_run::run(m, e, c, b));
        prefix(io_out(x), io_out(y)) && (!(x is Fuel) ==> y == x) && (x is Fuel || x == y)
    }),
{
    hide(sem_eff_run::run);
    lemma_adv_run(m, e, c, a);
    lemma_adv_run(m, e, c, b);
    lemma_adv_less(m, e, c, a, b);
    if let St::Halt(_) = adv(m, e, c, a) { }
}

/// What the run of any fuel makes, the machine makes.
proof fn lemma_made(w: Side, p0: Pt, e: EEnv, fuel: nat, a: nat, k: nat)
    requires even(w, p0, e, fuel, a, k),
    ensures made(mio(w, p0), sem_eff_run::run(w.m, e, p0.c, fuel)),
{
    hide(sem_eff_run::run);
    reveal(even);
    assert(fine(sem_eff_run::run(w.m, e, p0.c, a))) by { reveal(level); }
    if fuel <= a { lemma_fuel(w.m, e, p0.c, fuel, a); } else { lemma_fuel(w.m, e, p0.c, a, fuel); }
    let (x, y) = (sem_eff_run::run(w.m, e, p0.c, fuel), sem_eff_run::run(w.m, e, p0.c, a));
    lemma_made_of(mio(w, p0), x, y, k);
}

/// The environment begins as `p0` says.
proof fn lemma_begin(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, me: MirEnv)
    requires inv(p0), closed(w, inv), p0.c.io.len() == 0, answers(mio(w, p0), me),
    ensures follows(w.fx, env_of(me, places(w, inv, p0)), p0.ch, seq![]),
{
    hide(run);
    reveal(mio);
    let f = mio(w, p0);
    assert(p0.c.io =~= seq![]);
    lemma_chs_step(w, inv, p0, 0);
    lemma_run_none(w, p0.s, p0.k);
    assert(f(0) =~= io_in(p0.c.io));
    lemma_env(w, inv, p0, me, 0, p0.ch, p0.c.io, 0);
}

/// The exchanges `io` are allowed by some run of `out`.
pub open spec fn has_fuel(out: spec_fn(EEnv, nat) -> EOut, e: EEnv, io: Io) -> bool { exists|fuel: nat| allowed(#[trigger] out(e, fuel), io) }

/// **The simulation theorem**, for any run `out` that begins at `p0`.
pub proof fn theorem_sim(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, out: spec_fn(EEnv, nat) -> EOut, me: MirEnv)
    requires inv(p0), closed(w, inv), begins(w, p0, out), answers(mio(w, p0), me),
    ensures
        follows(w.fx, env_of(me, places(w, inv, p0)), p0.ch, seq![]), forall|n: nat| has_fuel(out, env_of(me, places(w, inv, p0)), #[trigger] mio(w, p0)(n)),
        forall|fuel: nat| made(mio(w, p0), #[trigger] out(env_of(me, places(w, inv, p0)), fuel)),
{
    hide(sem_eff_run::run);
    let (e, f) = (env_of(me, places(w, inv, p0)), mio(w, p0));
    lemma_begin(w, inv, p0, me);
    assert forall|n: nat| has_fuel(out, e, #[trigger] f(n)) by {
        let (a, k) = lemma_even(w, inv, p0, me, n);
        lemma_grows(w, p0);
        assert(level(f, out(e, a), k) && (n <= k || !(out(e, a) is Fuel))) by { reveal(even); }
        lemma_allowed_of(f, out(e, a), k, n);
    }
    assert forall|fuel: nat| made(f, #[trigger] out(e, fuel)) by {
        let (a, k) = lemma_even(w, inv, p0, me, fuel);
        lemma_made(w, p0, e, fuel, a, k);
    }
}

// ---- the row of `rt_start` ----

/// The pair at the entry of `rt_start`: what the MIR body begins with once its locals have their places, and the machine's state.
pub open spec fn starts_at(w: Side, img: Image, t: Boot, i: nat, x: Start, p0: Pt) -> bool {
    &&& w.z.ctx == (Ctx { fs: x.fs, code: code_of(img, x.base) }) && w.z.e == x.e && w.z.ret == boot_ret(t, x.base) && w.z.rsp0 == x.s.gpr[4]
    &&& p0.s == x.s && p0.k == 0 && p0.c.io.len() == 0 && honest_fx(w.fx)
    &&& forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) ==> mem_apart(main_mem(w.m, e, (x.base + t.recs) as nat))
    &&& forall|e: EEnv, n: nat| follows(w.fx, e, p0.ch, seq![]) ==> #[trigger] main_out(w.m, i, e, (x.base + t.recs) as nat, x.s.gpr[6], n) == sem_eff_run::run(w.m, e, p0.c, n)
}

/// From every entry the machine makes there is a closed relation that holds at the start.
pub open spec fn simulated(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat) -> bool {
    forall|x: Start| #[trigger] at_main(img, t, stk, x) ==> exists|w: Side, inv: spec_fn(Pt) -> bool, p0: Pt| #[trigger] simulates(w, inv, p0, img, t, i, x) && w.m == m
}

pub open spec fn simulates(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, img: Image, t: Boot, i: nat, x: Start) -> bool { inv(p0) && closed(w, inv) && starts_at(w, img, t, i, x, p0) }

/// **`rt_start` has its row** if the simulation goes through.
pub proof fn theorem_main(img: Image, m: MirCrate, t: Boot, i: nat, stk: nat)
    requires simulated(img, m, t, i, stk),
    ensures main_refines(img, m, t, i, stk),
{
    hide(same_io);
    assert forall|x: Start| #[trigger] at_main(img, t, stk, x) implies
        same_io(m, i, (x.base + t.recs) as nat, x.s.gpr[6], mach_io(img, x, boot_ret(t, x.base), x.s.gpr[4])) by {
        let (w, inv, p0) = choose|w: Side, inv: spec_fn(Pt) -> bool, p0: Pt| #[trigger] simulates(w, inv, p0, img, t, i, x) && w.m == m;
        lemma_same(w, inv, p0, img, t, i, x);
    }
}

/// The runs of `rt_start`'s body.
#[verifier::opaque]
pub open spec fn outs(w: Side, i: nat, at: nat, mode: u64) -> spec_fn(EEnv, nat) -> EOut { |e: EEnv, n: nat| main_out(w.m, i, e, at, mode, n) }

proof fn lemma_some_run(w: Side, i: nat, at: nat, mode: u64, e: EEnv, io: Io)
    requires has_fuel(outs(w, i, at, mode), e, io),
    ensures some_run(w.m, i, e, at, mode, io),
{
    reveal(outs);
    let k = choose|k: nat| allowed(#[trigger] outs(w, i, at, mode)(e, k), io);
    assert(allowed(main_out(w.m, i, e, at, mode, k), io));
}

/// `theorem_sim` for the runs of `rt_start`'s body.
proof fn lemma_fits(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, i: nat, at: nat, mode: u64, me: MirEnv)
    requires
        inv(p0), closed(w, inv), begins(w, p0, outs(w, i, at, mode)), answers(mio(w, p0), me), honest_fx(w.fx),
        forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) ==> mem_apart(main_mem(w.m, e, at)),
    ensures fits(w.m, i, at, mode, mio(w, p0), me, places(w, inv, p0)),
{
    hide(main_out);
    let e = env_of(me, places(w, inv, p0));
    let f = mio(w, p0);
    let out = outs(w, i, at, mode);
    theorem_sim(w, inv, p0, out, me);
    assert forall|n: nat| some_run(w.m, i, e, at, mode, #[trigger] f(n)) by {
        assert(has_fuel(out, e, mio(w, p0)(n)));
        lemma_some_run(w, i, at, mode, e, f(n));
    }
    assert forall|fuel: nat| made(f, #[trigger] main_out(w.m, i, e, at, mode, fuel)) by { reveal(outs); assert(made(f, out(e, fuel))); }
}

#[verifier::spinoff_prover]
proof fn lemma_same_start(w: Side, p0: Pt, img: Image, t: Boot, i: nat, x: Start)
    requires starts_at(w, img, t, i, x, p0),
    ensures
        mach_io(img, x, boot_ret(t, x.base), x.s.gpr[4]) == mio(w, p0), begins(w, p0, outs(w, i, (x.base + t.recs) as nat, x.s.gpr[6])), honest_fx(w.fx),
        forall|e: EEnv| #[trigger] follows(w.fx, e, p0.ch, seq![]) ==> mem_apart(main_mem(w.m, e, (x.base + t.recs) as nat)),
{
    assert(mach_io(img, x, boot_ret(t, x.base), x.s.gpr[4]) =~= mio(w, p0)) by { reveal(mio); }
    reveal(outs);
}

#[verifier::spinoff_prover]
proof fn lemma_same(w: Side, inv: spec_fn(Pt) -> bool, p0: Pt, img: Image, t: Boot, i: nat, x: Start)
    requires simulates(w, inv, p0, img, t, i, x),
    ensures same_io(w.m, i, (x.base + t.recs) as nat, x.s.gpr[6], mach_io(img, x, boot_ret(t, x.base), x.s.gpr[4])),
{
    let (at, mode) = ((x.base + t.recs) as nat, x.s.gpr[6]);
    let f = mach_io(img, x, boot_ret(t, x.base), x.s.gpr[4]);
    lemma_same_start(w, p0, img, t, i, x);
    assert forall|me: MirEnv| #[trigger] answers(f, me) implies exists|pl: Places| #[trigger] fits(w.m, i, at, mode, f, me, pl) by {
        lemma_fits(w, inv, p0, i, at, mode, me);
    }
}

} // verus!
