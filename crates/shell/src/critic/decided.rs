//! `master::decided_once` is part of what `act_ok` asks of each act of loss recovery: a life that is `life_ok` has it, so it adds nothing to
//! the master theorem and only names what is proved of it (docs/areas/cl-lift.md). And it refuses a packet decided twice, one never
//! sent, one acknowledged that no ACK frame received names, and one counted twice.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::payload::PacketKind;

verus! {

proof fn lemma_find_is(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(y) ==> y.k == k && y.pn == pn,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_find_is(xs.drop_last(), k, pn);
    }
}

/// What a packet's frames acknowledge, one of them names.
proof fn lemma_fate_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt) -> (i: int)
    requires
        !is_acked(q, x.k, x.pn),
        fate(h, cfg, l, q, o, n, x) == Some(false),
    ensures
        0 <= i < n <= o->Opened_p.frames.len(),
        names_pkt(o->Opened_p.frames[i], o->Opened_p.kind, x),
    decreases n,
{
    if fate(h, cfg, l, q, o, n - 1, x) is Some {
        lemma_fate_named(h, cfg, l, q, o, n - 1, x)
    } else {
        n - 1
    }
}

proof fn lemma_fated_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt)
    requires
        !is_acked(a, x.k, x.pn),
        fated(h, cfg, l, a, x) == Some(false),
    ensures
        ack_got(h, a, x.k, x.pn),
    decreases a.len(),
{
    let q = a.drop_last();
    assert(!is_acked(q, x.k, x.pn)) by {
        if is_acked(q, x.k, x.pn) {
            let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == x.k && n == x.pn);
            assert(a[i] == q[i]);
        }
    }
    let fs = frames_in(h, q);
    match a.last() {
        Act::Opened { at, p, .. } => {
            let i = lemma_fate_named(h, cfg, l, q, a.last(), p.frames.len() as int, x);
            assert(frames_in(h, a)[fs.len() + i].f == p.frames[i]);
        },
        _ => {
            lemma_fated_named(h, cfg, l, q, x);
            assert(frames_in(h, a) =~= fs);
        },
    }
}

proof fn lemma_act_decides(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
        x is Acked || x is Lost || x is Counted,
    ensures
        decides_new(h, a, x),
{
    match x {
        Act::Acked { k, pn } => {
            lemma_find_is(pkts(h, a), k, pn);
            lemma_fated_named(h, cfg, l, a, find_pkt(pkts(h, a), k, pn)->0);
        },
        Act::Lost { k, pn, .. } => lemma_find_is(pkts(h, a), k, pn),
        Act::Counted { k, pn, .. } => lemma_find_is(pkts(h, a), k, pn),
        _ => {},
    }
}

/// A life that is `life_ok` decides each packet once.
pub proof fn lemma_life_decided(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        decided_once(h, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies decides_new(h, l.acts.take(i), #[trigger] l.acts[i]) by {
        let x = l.acts[i];
        if x is Acked || x is Lost || x is Counted {
            assert(act_ok(h, cfg, l, l.acts.take(i), x));
            lemma_act_decides(h, cfg, l, l.acts.take(i), x);
        }
    }
}

/// ... and says what the packets it opened decided.
pub proof fn lemma_life_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        rulings_kept(h, cfg, l),
{
    reveal(rulings_kept);
    assert forall|i: int| 0 <= i < l.acts.len() implies #[trigger] ruled_right(h, cfg, l, l.acts, i) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        lemma_act_ruled(h, cfg, l, i);
    }
}

proof fn lemma_act_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
    match l.acts[i] {
        Act::Acked { .. } => lemma_acked_ruled(h, cfg, l, i),
        Act::Lost { .. } => lemma_lost_ruled(h, cfg, l, i),
        Act::Counted { .. } => lemma_counted_ruled(h, cfg, l, i),
        Act::Pto { .. } => lemma_pto_ruled(h, cfg, l, i),
        Act::Persist { .. } => lemma_persist_ruled(h, cfg, l, i),
        Act::Tick { .. } | Act::Opened { .. } | Act::Sent { .. } => lemma_moved_ruled(h, cfg, l, i),
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_acked_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
        l.acts[i] is Acked,
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
}

#[verifier::spinoff_prover]
proof fn lemma_lost_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
        l.acts[i] is Lost,
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
}

#[verifier::spinoff_prover]
proof fn lemma_counted_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
        l.acts[i] is Counted,
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
    reveal(to_count);
}

#[verifier::spinoff_prover]
proof fn lemma_pto_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
        l.acts[i] is Pto,
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
    reveal(pto_due);
}

#[verifier::spinoff_prover]
proof fn lemma_persist_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
        l.acts[i] is Persist,
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
    reveal(lasts_anew);
}

#[verifier::spinoff_prover]
proof fn lemma_moved_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        act_ok(h, cfg, l, l.acts.take(i), l.acts[i]),
        l.acts[i] is Tick || l.acts[i] is Opened || l.acts[i] is Sent,
    ensures
        ruled_right(h, cfg, l, l.acts, i),
{
    // (`act_ok`'s arms are read in `lemma_moved_waits` alone: with them here the query goes past the cap.)
    hide(act_ok);
    lemma_moved_waits(h, cfg, l, l.acts.take(i), l.acts[i]);
    lemma_shuts_quits(h, cfg, l, l.acts.take(i), l.acts[i]);
}

/// Such an act comes after what the ACK frames decide, unless the server only closes.
#[verifier::spinoff_prover]
proof fn lemma_moved_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        act_ok(h, cfg, l, a, x),
        x is Tick || x is Opened || x is Sent,
    ensures
        settled(h, cfg, l, a) || ending(h, cfg, l, a) || shuts(h, cfg, l, a, x),
{
}

/// The acts with which the server only closes (`master::act_ok`, `shuts`) are followed by its end.
proof fn lemma_shuts_quits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    ensures
        shuts(h, cfg, l, a, x) ==> quits(l.acts, a.len() as int),
{
    reveal(shuts);
}

proof fn lemma_act_used(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        act_ok(h, cfg, l, a, Act::Counted { k, pn, grow: true }),
    ensures
        is_acked(a, k, pn) && window_met(h, cfg, l, a, k, pn),
{
}

proof fn lemma_act_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        act_ok(h, cfg, l, a, Act::Pto { k }),
    ensures
        probe_let(h, cfg, l, a),
{
}

/// ... and lets the window grow only for a packet that found it used.
pub proof fn lemma_life_used(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        grows_met(h, cfg, l),
{
    hide(act_ok);
    reveal(grows_met);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(
        l.acts.take(i), k, pn) && window_met(h, cfg, l, l.acts.take(i), k, pn)) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        if let Act::Counted { k, pn, grow } = l.acts[i] {
            if grow {
                lemma_act_used(h, cfg, l, l.acts.take(i), k, pn);
            }
        }
    }
}

/// ... and lets no probe timeout expire while the amplification limit lets nothing go.
pub proof fn lemma_life_let(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        probes_let(h, cfg, l),
{
    hide(act_ok);
    reveal(probes_let);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Pto implies probe_let(h, cfg, l, l.acts.take(i)) by {
        assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
        lemma_act_let(h, cfg, l, l.acts.take(i), l.acts[i]->Pto_k);
    }
}

/// A window that grows for a packet, though at every moment since it left the window and the burst limit had room for a full datagram, is
/// refused.
pub proof fn lemma_unused_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, k: PacketKind, pn: u64, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] == (Act::Counted { k, pn, grow: true }),
        forall|n: int| 0 <= n <= m && find_pkt(pkts(h, ls[j].acts.take(n)), k, pn) is Some ==> forall|to: Addr| !#[trigger] window_full(
            h, cfg, ls[j], ls[j].acts.take(n), to),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(m);
    assert(!window_met(h, cfg, ls[j], a, k, pn)) by {
        assert forall|n: int| 0 <= n <= a.len() implies #[trigger] a.take(n) == ls[j].acts.take(n) by {
            assert(a.take(n) =~= ls[j].acts.take(n));
        }
    }
    assert(!grows_met(h, cfg, ls[j])) by {
        reveal(grows_met);
    }
}

/// A packet acknowledged that the last packet opened does not acknowledge is refused, whoever named it before.
pub proof fn lemma_acked_unfated_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, k: PacketKind, pn: u64, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] == (Act::Acked { k, pn }),
        find_pkt(pkts(h, ls[j].acts.take(m)), k, pn) matches Some(y) ==> fated(h, cfg, ls[j], ls[j].acts.take(m), y) != Some(false),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!ruled_right(h, cfg, ls[j], ls[j].acts, m));
    assert(!rulings_kept(h, cfg, ls[j])) by {
        reveal(rulings_kept);
    }
}

/// A probe timeout that is not due is refused.
pub proof fn lemma_pto_early_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, k: PacketKind, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] == (Act::Pto { k }),
        pto_at(h, cfg, ls[j], ls[j].acts.take(m), k) matches Some(t) ==> t > time_of(h, ls[j].acts.take(m)),
    ensures
        !recovery_proved(h, cfg, ls),
{
    reveal(pto_due);
    assert(!ruled_right(h, cfg, ls[j], ls[j].acts, m));
    assert(!rulings_kept(h, cfg, ls[j])) by {
        reveal(rulings_kept);
    }
}

/// One act that no ruling allows is enough.
#[verifier::spinoff_prover]
proof fn lemma_ruled_wrong(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        !ruled_right(h, cfg, ls[j], ls[j].acts, m),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!rulings_kept(h, cfg, ls[j])) by {
        reveal(rulings_kept);
    }
}

/// No probe timeout of 1-RTT packets is due before the handshake is complete.
#[verifier::spinoff_prover]
proof fn lemma_no_data_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !hs_complete(h, cfg, l, a),
    ensures
        !pto_due(h, cfg, l, a, PacketKind::OneRtt),
{
    reveal(pto_due);
    assert(pto_at(h, cfg, l, a, PacketKind::OneRtt) is None);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# An endpoint MUST NOT set its PTO timer for the Application Data
//# packet number space until the handshake is confirmed.
/// MM-179 (fixed): one for 1-RTT packets before the handshake is complete, however late the clock is.
pub proof fn lemma_pto_unfinished_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] == (Act::Pto { k: PacketKind::OneRtt }),
        !hs_complete(h, cfg, ls[j], ls[j].acts.take(m)),
    ensures
        !recovery_proved(h, cfg, ls),
{
    lemma_no_data_pto(h, cfg, ls[j], ls[j].acts.take(m));
    lemma_ruled_wrong(h, cfg, ls, j, m, x);
}

/// A probe timeout that expires while the amplification limit lets nothing go is refused.
pub proof fn lemma_pto_shut_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, k: PacketKind, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] == (Act::Pto { k }),
        !probe_let(h, cfg, ls[j], ls[j].acts.take(m)),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!probes_let(h, cfg, ls[j])) by {
        reveal(probes_let);
    }
}

/// Persistent congestion that no two packets show is refused: with each packet lost, or each pair of them, that is too close, or with a packet
/// acknowledged between.
pub proof fn lemma_persist_unshown_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, to: Addr, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] == (Act::Persist { to }),
        forall|i: int, n: int| !#[trigger] persistent_loss(h, cfg, ls[j], ls[j].acts.take(m), to, i, n),
    ensures
        !recovery_proved(h, cfg, ls),
{
    reveal(lasts_anew);
    assert(!ruled_right(h, cfg, ls[j], ls[j].acts, m));
    assert(!rulings_kept(h, cfg, ls[j])) by {
        reveal(rulings_kept);
    }
}

/// A datagram with more than a close, sent while something that the last packet decided is not done, is refused.
pub proof fn lemma_sent_unsettled_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, n: int, f: int, x: Addr)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        one_address(h, ls[j], x),
        ls[j].acts[m] is Sent,
        0 <= n < ls[j].acts[m]->Sent_ps.len() && 0 <= f < ls[j].acts[m]->Sent_ps[n].frames.len(),
        !(ls[j].acts[m]->Sent_ps[n].frames[f] is ConnectionClose),
        !settled(h, cfg, ls[j], ls[j].acts.take(m)),
        !ending(h, cfg, ls[j], ls[j].acts.take(m)),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!quits(ls[j].acts, m));
    assert(!ruled_right(h, cfg, ls[j], ls[j].acts, m));
    assert(!rulings_kept(h, cfg, ls[j])) by {
        reveal(rulings_kept);
    }
}

/// A packet acknowledged or lost after it was one of them already is refused.
pub proof fn lemma_decided_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int, k: PacketKind, pn: u64)
    requires
        0 <= j < ls.len(),
        0 <= i < m < ls[j].acts.len(),
        crate::decided::decides(ls[j].acts[i], k, pn),
        crate::decided::decides(ls[j].acts[m], k, pn),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(m);
    assert(a[i] == ls[j].acts[i]);
    assert(!decides_new(h, a, ls[j].acts[m]));
    assert(!decided_once(h, ls[j]));
}

/// A packet that the congestion controller took twice is refused.
pub proof fn lemma_counted_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, m: int, k: PacketKind, pn: u64, g: bool, g2: bool)
    requires
        0 <= j < ls.len(),
        0 <= i < m < ls[j].acts.len(),
        ls[j].acts[i] == (Act::Counted { k, pn, grow: g }),
        ls[j].acts[m] == (Act::Counted { k, pn, grow: g2 }),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(m);
    assert(a[i] == ls[j].acts[i]);
    assert(!decides_new(h, a, ls[j].acts[m]));
    assert(!decided_once(h, ls[j]));
}

/// A packet acknowledged that the connection has not sent is refused: before its first datagram, any.
pub proof fn lemma_acked_unsent_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, k: PacketKind, pn: u64)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        ls[j].acts[m] == (Act::Acked { k, pn }),
        forall|i: int| 0 <= i < m ==> !(#[trigger] ls[j].acts[i] is Sent),
    ensures
        !recovery_proved(h, cfg, ls),
{
    let a = ls[j].acts.take(m);
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] is Sent) by {
        assert(a[i] == ls[j].acts[i]);
    }
    lemma_nothing_sent(h, a);
    assert(!decides_new(h, a, ls[j].acts[m]));
    assert(!decided_once(h, ls[j]));
}

/// A packet acknowledged that no ACK frame received names is refused.
pub proof fn lemma_acked_unnamed_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int, k: PacketKind, pn: u64)
    requires
        0 <= j < ls.len(),
        0 <= m < ls[j].acts.len(),
        ls[j].acts[m] == (Act::Acked { k, pn }),
        !ack_got(h, ls[j].acts.take(m), k, pn),
    ensures
        !recovery_proved(h, cfg, ls),
{
    assert(!decides_new(h, ls[j].acts.take(m), ls[j].acts[m]));
    assert(!decided_once(h, ls[j]));
}

proof fn lemma_nothing_sent(h: Seq<Ev>, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Sent),
    ensures
        pkts(h, a).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(!(a[a.len() - 1] is Sent));
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !(#[trigger] a.drop_last()[i] is Sent) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_nothing_sent(h, a.drop_last());
    }
}

} // verus!
