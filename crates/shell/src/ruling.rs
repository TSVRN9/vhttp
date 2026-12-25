//! What the acts acknowledge and lose is what the model says (`master::fated`; RFC 9002 A.7, §6.1; master clause B7): each `Acked` act is of a
//! packet that the last packet opened acknowledged, each `Lost` one of a packet it did not; and once recovery did its frames' steps, nothing that
//! it decided is left undone (`master::settled`). Of the packets that had left when that last packet was opened (`heard_len`): the numbers of
//! those that leave later are news to it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::doomed::*;
use crate::fated::*;
use crate::judged::*;
use crate::master::*;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{detects, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// How many packets the life had sent when the last packet was opened.
pub open spec fn heard_len(h: Seq<Ev>, a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else if a.last() is Opened {
        pkts(h, a.drop_last()).len()
    } else {
        heard_len(h, a.drop_last())
    }
}

/// Packet `j` of those is `pn` of `k`, and counts.
pub open spec fn known(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, j: int) -> bool {
    0 <= j < heard_len(h, a) && j < pkts(h, a).len() && pkts(h, a)[j].k == k && pkts(h, a)[j].pn == pn && pkts(h, a)[j].counts
}

/// The act `y` after `a` acknowledges or loses what the last packet opened did.
pub open spec fn ruled_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    match y {
        Act::Acked { k, pn } => !decided(a, k, pn) ==> forall|j: int| #[trigger] known(h, a, k, pn, j) ==> fated(h, cfg, l, a, pkts(h, a)[j]) == Some(false),
        Act::Lost { k, pn } => !decided(a, k, pn) ==> forall|j: int| #[trigger] known(h, a, k, pn, j) ==> fated(h, cfg, l, a, pkts(h, a)[j]) != Some(false),
        _ => true,
    }
}

/// Every act of `a`.
#[verifier::opaque]
pub open spec fn all_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int| 0 <= m < a.len() ==> ruled_as(h, cfg, l, a.take(m), #[trigger] a[m])
}

/// The last packet opened decided nothing that no act says.
#[verifier::opaque]
pub open spec fn over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|j: int| 0 <= j < heard_len(h, a) && j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts && !decided(a, pkts(h, a)[j].k, pkts(h, a)[j].pn)
        ==> fated(h, cfg, l, a, pkts(h, a)[j]) is None
}

pub open spec fn rulings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    all_ruled(h, cfg, l, a) && over(h, cfg, l, a)
}

pub proof fn lemma_rulings_none(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        rulings(h, cfg, l, Seq::empty()),
{
    reveal(all_ruled);
    reveal(over);
}

pub proof fn lemma_all_ruled_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        all_ruled(h, cfg, l, a),
        ruled_as(h, cfg, l, a, y),
    ensures
        all_ruled(h, cfg, l, a.push(y)),
{
    reveal(all_ruled);
    let b = a.push(y);
    assert forall|m: int| 0 <= m < b.len() implies ruled_as(h, cfg, l, b.take(m), #[trigger] b[m]) by {
        if m < a.len() {
            assert(b.take(m) =~= a.take(m));
            assert(b[m] == a[m]);
        } else {
            assert(b.take(m) =~= a);
        }
    }
}

/// What a later act that opens nothing leaves alone.
pub proof fn lemma_unopened_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        !(y is Opened),
    ensures
        heard_len(h, a.push(y)) == heard_len(h, a),
        pkts(h, a).is_prefix_of(pkts(h, a.push(y))),
        forall|x: Pkt| #[trigger] fated(h, cfg, l, a.push(y), x) == fated(h, cfg, l, a, x),
{
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    assert(b.last() == y);
    assert(pkts(h, b).take(pkts(h, a).len() as int) =~= pkts(h, a));
}

/// Acts that open nothing, and acknowledge and lose only what is due.
proof fn lemma_rulings_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        rulings(h, cfg, l, a),
        !(y is Opened) && !(y is Acked),
    ensures
        rulings(h, cfg, l, a.push(y)),
{
    let b = a.push(y);
    lemma_heard_in(h, a);
    lemma_unopened_push(h, cfg, l, a, y);
    lemma_one_more(a, y);
    assert(ruled_as(h, cfg, l, a, y)) by {
        if let Act::Lost { k, pn } = y {
            if !decided(a, k, pn) {
                assert forall|j: int| #[trigger] known(h, a, k, pn, j) implies fated(h, cfg, l, a, pkts(h, a)[j]) != Some(false) by {
                    reveal(over);
                }
            }
        }
    }
    lemma_all_ruled_push(h, cfg, l, a, y);
    assert(over(h, cfg, l, b)) by {
        reveal(over);
        assert forall|j: int| 0 <= j < heard_len(h, b) && j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
            implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
            assert(pkts(h, b)[j] == pkts(h, a)[j]);
            assert(decided(a, pkts(h, a)[j].k, pkts(h, a)[j].pn) ==> decided(b, pkts(h, a)[j].k, pkts(h, a)[j].pn));
        }
    }
}

pub proof fn lemma_heard_in(h: Seq<Ev>, a: Seq<Act>)
    ensures
        heard_len(h, a) <= pkts(h, a).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_heard_in(h, a.drop_last());
    }
}

pub proof fn lemma_rulings_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        rulings(h, cfg, l, a),
        forall|i: int| 0 <= i < ys.len() ==> !((#[trigger] ys[i]) is Opened) && !(ys[i] is Acked),
    ensures
        rulings(h, cfg, l, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Opened) && !(zs[i] is Acked) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rulings_add(h, cfg, l, a, zs);
        assert(a + ys =~= (a + zs).push(ys.last()));
        assert(!(ys[ys.len() - 1] is Opened));
        lemma_rulings_push(h, cfg, l, a + zs, ys.last());
    }
}

// =====================================================================================================================
// A packet
// =====================================================================================================================

/// Frames that name no packet of `x`'s space, or no packet at all, decide nothing of `x`.
pub proof fn lemma_fate_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt)
    requires
        !decided(q, x.k, x.pn),
        x.k != o->Opened_p.kind || forall|i: int| 0 <= i < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[i]) is Ack),
    ensures
        fate(h, cfg, l, q, o, n, x) is None,
    decreases n,
{
    if 0 < n <= o->Opened_p.frames.len() {
        lemma_fate_none(h, cfg, l, q, o, n - 1, x);
        if x.k == o->Opened_p.kind {
            assert(!(o->Opened_p.frames[n - 1] is Ack));
            assert(!news(h, cfg, l, q, o, n - 1));
        }
    }
}

/// A packet with no ACK frame.
pub proof fn lemma_rulings_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        rulings(h, cfg, l, a),
        y is Opened,
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        rulings(h, cfg, l, a.push(y)),
{
    let b = a.push(y);
    let n = y->Opened_p.frames.len() as int;
    lemma_all_ruled_push(h, cfg, l, a, y);
    lemma_one_more(a, y);
    assert(b.drop_last() =~= a && b.last() == y);
    assert(pkts(h, b) =~= pkts(h, a));
    reveal(over);
    assert forall|j: int| 0 <= j < heard_len(h, b) && j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
        implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
        let x = pkts(h, b)[j];
        assert(!decided(a, x.k, x.pn));
        lemma_fate_none(h, cfg, l, a, y, n, x);
    }
}

/// After the packet `y`, acts `ys` of recovery: `fated` is `y`'s.
pub proof fn lemma_fated_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>)
    requires
        y is Opened,
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        heard_len(h, a.push(y) + ys) == pkts(h, a).len(),
        pkts(h, a.push(y) + ys) == pkts(h, a),
        forall|x: Pkt| #[trigger] fated(h, cfg, l, a.push(y) + ys, x) == fate(h, cfg, l, a, y, y->Opened_p.frames.len() as int, x),
    decreases ys.len(),
{
    let b = a.push(y);
    if ys.len() == 0 {
        assert(b + ys =~= b);
        assert(b.drop_last() =~= a && b.last() == y);
        assert(pkts(h, b) =~= pkts(h, a));
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_fated_rec(h, cfg, l, a, y, zs);
        assert(is_rec(ys[ys.len() - 1]));
        assert(b + ys =~= (b + zs).push(ys.last()));
        lemma_unopened_push(h, cfg, l, b + zs, ys.last());
        assert((b + ys).drop_last() =~= b + zs);
        assert(pkts(h, b + ys) =~= pkts(h, b + zs));
    }
}

/// The verdicts of one step.
#[verifier::spinoff_prover]
proof fn lemma_ruled_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, zs: Seq<Act>, s: LdState, act: LdAct, t: LdState, addrs: Map<PathId, Addr>, n: int)
    requires
        y is Opened,
        forall|i: int| 0 <= i < zs.len() ==> is_rec(#[trigger] zs[i]),
        all_ruled(h, cfg, l, a.push(y) + zs),
        doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s, act),
        picks_in(s, act),
        0 <= n <= step_acts(s, act, t, addrs).len(),
    ensures
        all_ruled(h, cfg, l, a.push(y) + (zs + step_acts(s, act, t, addrs).take(n))),
    decreases n,
{
    let ys = step_acts(s, act, t, addrs);
    let b = a.push(y);
    if n == 0 {
        assert(zs + ys.take(0) =~= zs);
    } else {
        lemma_ruled_step(h, cfg, l, a, y, zs, s, act, t, addrs, n - 1);
        let us = zs + ys.take(n - 1);
        let x = ys[n - 1];
        lemma_step_rec(s, act, t, addrs);
        assert forall|i: int| 0 <= i < us.len() implies is_rec(#[trigger] us[i]) by {
            assert(us[i] == if i < zs.len() { zs[i] } else { ys[i - zs.len()] });
        }
        lemma_fated_rec(h, cfg, l, a, y, us);
        assert(b + (zs + ys.take(n)) =~= (b + us).push(x));
        assert(ruled_as(h, cfg, l, b + us, x)) by {
            lemma_step_is(s, act, t, addrs);
            let d = detects(s, act);
            if x is Acked || x is Lost {
                assert(x == verdict(d[n - 1]));
                assert(doom(h, cfg, l, a, y, y->Opened_p.frames.len() as int, d[n - 1]));
                assert(space_kind(sp(y->Opened_p.kind) as nat) == y->Opened_p.kind);
            }
        }
        lemma_all_ruled_push(h, cfg, l, b + us, x);
    }
}

/// The packets a step takes are in flight.
pub open spec fn picks_in(s: LdState, act: LdAct) -> bool {
    quic::api_spec::ld_fate::picks(act) matches Some((k, x, y)) ==> 0 <= x <= y <= s.fl[sp(k)].len()
}

/// The verdicts of steps `i` to `j`, the packet's.
#[verifier::spinoff_prover]
pub proof fn lemma_ruled_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        y is Opened,
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        all_ruled(h, cfg, l, a),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, j),
    ensures
        all_ruled(h, cfg, l, a.push(y) + run_acts(r, addrs, i, j)),
    decreases j - i,
{
    let b = a.push(y);
    if i == j {
        assert(b + run_acts(r, addrs, i, j) =~= b);
        lemma_all_ruled_push(h, cfg, l, a, y);
    } else {
        let (s, act, t) = (r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to);
        assert(doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, j - 1) && doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s, act)) by {
            reveal(doomed);
        }
        lemma_ruled_run(h, cfg, l, a, y, r, addrs, i, j - 1);
        let (zs, ys) = (run_acts(r, addrs, i, j - 1), step_acts(s, act, t, addrs));
        lemma_steps_rec(r, addrs, i, j - 1);
        assert(picks_in(s, act)) by {
            quic::api_spec::ld_thm::lemma_at(r, j - 1);
            quic::api_spec::ld_thm::lemma_shaped(r, j - 1);
            quic::api_spec::ld_fate::lemma_picks(s, act, t);
        }
        lemma_ruled_step(h, cfg, l, a, y, zs, s, act, t, addrs, ys.len() as int);
        assert(ys.take(ys.len() as int) =~= ys);
        assert(run_acts(r, addrs, i, j) == zs + ys);
    }
}

/// Once the packet's steps are done, nothing of it is left: `c` are the acts then, whose undecided packets are those in flight in `s`.
#[verifier::spinoff_prover]
pub proof fn lemma_over_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>, s: LdState, z: PathId, x: Addr)
    requires
        y is Opened,
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
        mid(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s, z, x),
        forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) ==> decided(a.push(y) + ys, k, pn),
        forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == y->Opened_p.kind && pkts(h, a)[j].counts ==> !decided(
            a.push(y) + ys,
            y->Opened_p.kind,
            pkts(h, a)[j].pn,
        ) == aloft(s.fl[sp(y->Opened_p.kind)], pkts(h, a)[j], z),
    ensures
        over(h, cfg, l, a.push(y) + ys),
{
    reveal(over);
    let (c, n) = (a.push(y) + ys, y->Opened_p.frames.len() as int);
    lemma_fated_rec(h, cfg, l, a, y, ys);
    assert forall|j: int| 0 <= j < heard_len(h, c) && j < pkts(h, c).len() && (#[trigger] pkts(h, c)[j]).counts && !decided(c, pkts(h, c)[j].k, pkts(h, c)[j].pn)
        implies fated(h, cfg, l, c, pkts(h, c)[j]) is None by {
        let p = pkts(h, c)[j];
        assert(p == pkts(h, a)[j]);
        if p.k == y->Opened_p.kind {
            reveal(mid);
        } else {
            lemma_fate_none(h, cfg, l, a, y, n, p);
        }
    }
}

} // verus!
