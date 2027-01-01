//! "Numbers used up" as a reason to drop a state, in the Gone clause (`master::gone_ok`, `gone_idle::gone_excused`): a connection that the
//! numbers of a space closed for good is one that `master::spent` says so of. quic hands on which space could number no packet more
//! (`numbered::lemma_end_count`, `quictls::ends::lemma_dry_transmit`), and the acts say the same: of 1-RTT the largest number quic took as
//! acknowledged is no less than any that an ACK frame of the acts names, for the connection was open and so read every frame (RFC 9001 §6.1);
//! below 1-RTT each datagram has one packet of the space, sealed under the only keys it has, and the space is not done with.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_gone::*;
use crate::blind_rest::*;
use crate::client_reset::lemma_view_told;
use crate::closing_frame::took;
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::moved_over::{said_from, said_moved};
use crate::numbers::nums;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::whole;
use crate::wrote::*;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_no_pn, lemma_unfold_v_out_log, lemma_unfold_v_phase_spec, lemma_unfold_v_sent};
use quic::api_spec::numbered::{numbered, spent_all, spent_count};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::pkt_retires;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::api_spec::qs_nums::behind;
use quictls::qsg::recs::last_dgram;
use quictls::shut::closes_it;
use quic::api_spec::p4d::conf_limit;
use quic::codes::PN_MAX;
use quic::datagram::SpecOutDatagram;
use vstd::arithmetic::power2::pow2;
use quictls::ends::*;
use quictls::resets::{last_retires, tail_of};

verus! {

/// What the logs of a connection with one path show of its end: a close of ours or of the client's, or a reset. The client's asking us to
/// retire connection IDs is none: quic ends a connection for that only when another path holds the ID that was left (`retire_end`).
pub open spec fn told_end(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some || token_came(h, a, at)
}

/// `told_end`, or a PATH_CHALLENGE of ours that no answer came to: `master::end_told` but for its numbers and `told_retire`.
pub open spec fn told_why(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    told_end(h, a, at) || asked_path(h, a)
}

/// The packets of a space are at the number where the server stops counting them used.
pub open spec fn numbers_out(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
}

/// `gone_told::gone_else_said` but for numbers that no `master::spent` follows from: those count only with a close of ours that the acts
/// show the reason of and that never went, as one to a client that never proved its address does.
pub open spec fn gone_else_dry(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    told_why(h, a, at) || (unproved(a) || numbers_out(h, a)) && shut_said(h, cfg, l, a)
}

/// Why a connection that closed for good is over, with its numbers told as `master::spent` tells them.
pub open spec fn dry_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    told_end(h, a, at) || spent(h, cfg, l, a) || numbers_out(h, a) && shut_said(h, cfg, l, a)
}

/// The client's asking us to retire connection IDs excuses nothing by itself.
pub proof fn lemma_retire_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        closed_by_us(h, a) is None,
        last_close(frames_in(h, a)) is None,
        !token_came(h, a, at),
        !asked_path(h, a),
        !unproved(a),
        !numbers_out(h, a),
    ensures
        !gone_else_dry(h, cfg, l, a, at),
{
}

/// No view of slot `c` up to `i` was ended by a packet that has us retire connection IDs.
#[verifier::opaque]
pub open spec fn unretired(run: Seq<SpecServer>, c: ConnId, i: int) -> bool {
    forall|m: int| 0 <= m <= i && #[trigger] stays(run, c, m, i) ==> !retire_end(run[m].slots[c].q.h3s.conn)
}

// =====================================================================================================================
// Acts that take nothing in
// =====================================================================================================================

pub(crate) proof fn lemma_count_add(x: Seq<Pkt>, y: Seq<Pkt>, k: PacketKind)
    ensures
        count_of(x + y, k) == count_of(x, k) + count_of(y, k),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        lemma_count_add(x, y.drop_last(), k);
        assert((x + y).drop_last() =~= x + y.drop_last());
    }
}

/// All that `dry_told` reads stays, or only grows.
pub open spec fn grown_quietly(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& a.is_prefix_of(b)
    &&& frames_in(h, b) == frames_in(h, a)
    &&& tls(h, cfg, l, b) == tls(h, cfg, l, a)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) ==> discarded(h, cfg, l, a, k)
    &&& forall|k: PacketKind| #[trigger] count_of(pkts(h, b), k) >= count_of(pkts(h, a), k)
    &&& forall|k: PacketKind, g: nat| #[trigger] sealed(b, k, g) >= sealed(a, k, g)
    &&& forall|k: PacketKind| #[trigger] sent_since_ack(h, b, k) >= sent_since_ack(h, a, k)
    &&& closed_by_us(h, a) is Some ==> closed_by_us(h, b) is Some
}

#[verifier::spinoff_prover]
proof fn lemma_quietly(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !is_rx(#[trigger] b[i]),
    ensures
        grown_quietly(h, cfg, l, a, b),
    decreases b.len(),
{
    hide(tls::server::spec_on_crypto);
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(a.is_prefix_of(q)) by {
            assert(a =~= q.take(a.len() as int));
        }
        assert forall|i: int| a.len() <= i < q.len() implies !is_rx(#[trigger] q[i]) by {
            assert(q[i] == b[i]);
        }
        lemma_quietly(h, cfg, l, a, q);
        assert(!is_rx(b[b.len() - 1]));
        let x = b.last();
        assert(frames_in(h, b) =~= frames_in(h, q));
        assert(tls(h, cfg, l, b) == tls(h, cfg, l, q));
        assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) implies discarded(h, cfg, l, q, k) by {
            if k is Initial {
                let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
                assert(q[i] == b[i]);
            }
        }
        let more = match x {
            Act::Sent { at, ps, .. } => ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p)),
            _ => Seq::empty(),
        };
        assert(pkts(h, b) =~= pkts(h, q) + more);
        assert forall|k: PacketKind| #[trigger] count_of(pkts(h, b), k) >= count_of(pkts(h, q), k) by {
            lemma_count_add(pkts(h, q), more, k);
        }
        assert forall|k: PacketKind| #[trigger] sent_since_ack(h, b, k) >= sent_since_ack(h, q, k) by {
            let f = |y: Pkt| y.k == k && !(top_named(frames_in(h, q), k) matches Some(n) && n >= y.pn);
            Seq::filter_distributes_over_add(pkts(h, q), more, f);
            assert(sent_since_ack(h, b, k) == pkts(h, b).filter(f).len());
            assert(sent_since_ack(h, q, k) == pkts(h, q).filter(f).len());
        }
        assert(b.drop_last() == q);
        assert(closed_by_us(h, a) is Some ==> closed_by_us(h, b) is Some);
        assert forall|k: PacketKind, g: nat| #[trigger] sealed(b, k, g) >= sealed(a, k, g) by {
            assert(sealed(b, k, g) >= sealed(q, k, g));
        }
        assert forall|k: PacketKind| #[trigger] count_of(pkts(h, b), k) >= count_of(pkts(h, a), k) by {
            assert(count_of(pkts(h, b), k) >= count_of(pkts(h, q), k));
        }
        assert forall|k: PacketKind| #[trigger] sent_since_ack(h, b, k) >= sent_since_ack(h, a, k) by {
            assert(sent_since_ack(h, b, k) >= sent_since_ack(h, q, k));
        }
        assert(a.is_prefix_of(b));
    }
}

/// `gone_else_dry`, with a reason that `m`, the life `l` with loss recovery's acts, has too (`moved_over::said_moved`).
pub open spec fn else_dry_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int) -> bool {
    told_why(h, a, at) || (unproved(a) || numbers_out(h, a)) && said_moved(h, cfg, l, m, a)
}

/// `dry_told`, the same.
pub open spec fn dry_told_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int) -> bool {
    told_end(h, a, at) || spent(h, cfg, l, a) || numbers_out(h, a) && said_moved(h, cfg, l, m, a)
}

/// A reason shown stays one as acts are added that open nothing.
proof fn lemma_moved_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        !works_on(b, a.len() as int),
    ensures
        said_moved(h, cfg, l, m, a) ==> said_moved(h, cfg, l, m, b),
{
    hide(close_known);
    reveal(said_moved);
    if said_moved(h, cfg, l, m, a) {
        let n = choose|n: int| #[trigger] said_from(h, cfg, l, m, a, n);
        assert(b.take(n) =~= a.take(n));
        assert(!works_on(b, n)) by {
            assert forall|i: int| n <= i < b.len() implies !live_act(#[trigger] b[i]) by {
                if i < a.len() {
                    assert(a[i] == b[i]);
                    assert(!works_on(a, n));
                } else if live_act(b[i]) {
                    assert(works_on(b, a.len() as int));
                }
            }
        }
        assert(said_from(h, cfg, l, m, b, n));
    }
}

/// So what `dry_told` says of `a` it says of `b`, which sent only closes besides.
#[verifier::spinoff_prover]
pub proof fn lemma_dry_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, at2: int)
    requires
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !is_rx(#[trigger] b[i]),
        !works_on(b, a.len() as int),
        at <= at2,
    ensures
        dry_told(h, cfg, l, a, at) ==> dry_told(h, cfg, l, b, at2),
        numbers_out(h, a) ==> numbers_out(h, b),
        spent(h, cfg, l, a) ==> spent(h, cfg, l, b),
        shut_said(h, cfg, l, a) ==> shut_said(h, cfg, l, b),
        dry_told_moved(h, cfg, l, m, a, at) ==> dry_told_moved(h, cfg, l, m, b, at2),
        said_moved(h, cfg, l, m, a) ==> said_moved(h, cfg, l, m, b),
        told_end(h, a, at) ==> told_end(h, b, at2),
{
    hide(close_known);
    lemma_moved_on(h, cfg, l, m, a, b);
    lemma_quietly(h, cfg, l, a, b);
    lemma_token_later(h, a, b, at, at2);
    if shut_said(h, cfg, l, a) {
        let n = choose|n: int| #[trigger] shut_from(h, cfg, l, a, n);
        assert(b.take(n) =~= a.take(n));
        assert(!works_on(b, n)) by {
            assert forall|i: int| n <= i < b.len() implies !live_act(#[trigger] b[i]) by {
                if i < a.len() {
                    assert(a[i] == b[i]);
                    assert(!works_on(a, n));
                } else if live_act(b[i]) {
                    assert(works_on(b, a.len() as int));
                }
            }
        }
        assert(shut_from(h, cfg, l, b, n));
    }
    if numbers_out(h, a) {
        let k = choose|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k);
        assert(count_of(pkts(h, b), k) >= spent_count(k));
    }
    if spent(h, cfg, l, a) {
        assert forall|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) implies !space_done(h, cfg, l, b, k) by {
            assert(discarded(h, cfg, l, b, k) ==> discarded(h, cfg, l, a, k));
        }
        if exists|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k) {
            let k = choose|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k);
            assert(sent_since_ack(h, b, k) >= sent_since_ack(h, a, k));
            assert(!space_done(h, cfg, l, b, k) && untold(h, b, k));
        }
        assert(spent(h, cfg, l, b));
    }
}

// =====================================================================================================================
// What each datagram of a life was sealed with
// =====================================================================================================================

/// Below 1-RTT a space has one generation of keys.
pub open spec fn flat(a: Seq<Act>) -> bool {
    forall|n: int, j: int|
        0 <= n < a.len() && a[n] is Sent && 0 <= j < a[n]->Sent_ps.len() && !((#[trigger] a[n]->Sent_ps[j]).kind is OneRtt) ==> (#[trigger] a[n])->Sent_gens[j] == 0
}

/// A datagram has one packet of a space.
pub open spec fn one_each(a: Seq<Act>) -> bool {
    forall|n: int, i: int, j: int|
        0 <= n < a.len() && (#[trigger] a[n]) is Sent && 0 <= i < j < a[n]->Sent_ps.len() ==> (#[trigger] a[n]->Sent_ps[i]).kind
            != (#[trigger] a[n]->Sent_ps[j]).kind
}

proof fn lemma_count_one(s: Seq<Pkt>, k: PacketKind)
    requires
        forall|i: int, j: int| 0 <= i < j < s.len() && (#[trigger] s[i]).k == k ==> (#[trigger] s[j]).k != k,
    ensures
        count_of(s, k) <= 1,
        count_of(s, k) == 1 ==> exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).k == k,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < p.len() && (#[trigger] p[i]).k == k implies (#[trigger] p[j]).k != k by {
            assert(p[i] == s[i] && p[j] == s[j]);
        }
        lemma_count_one(p, k);
        if count_of(p, k) == 1 {
            let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).k == k;
            assert(p[i] == s[i]);
            assert(s[s.len() - 1].k != k);
        } else if s.last().k == k {
            assert(s[s.len() - 1].k == k);
        }
    }
}

/// So a space's packets are no more than the datagrams its only key sealed.
#[verifier::spinoff_prover]
proof fn lemma_sealed_count(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        !(k is OneRtt),
        flat(a),
        one_each(a),
    ensures
        count_of(pkts(h, a), k) <= sealed(a, k, 0),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert(flat(q)) by {
            assert forall|n: int, j: int|
                0 <= n < q.len() && q[n] is Sent && 0 <= j < q[n]->Sent_ps.len() && !((#[trigger] q[n]->Sent_ps[j]).kind is OneRtt) implies (#[trigger] q[n])->Sent_gens[j] == 0 by {
                assert(q[n] == a[n]);
                assert(a[n]->Sent_ps[j] == q[n]->Sent_ps[j]);
            }
        }
        assert(one_each(q)) by {
            assert forall|n: int, i: int, j: int|
                0 <= n < q.len() && (#[trigger] q[n]) is Sent && 0 <= i < j < q[n]->Sent_ps.len() implies (#[trigger] q[n]->Sent_ps[i]).kind
                    != (#[trigger] q[n]->Sent_ps[j]).kind by {
                assert(q[n] == a[n]);
                assert(a[n]->Sent_ps[i] == q[n]->Sent_ps[i]);
            }
        }
        lemma_sealed_count(h, q, k);
        let n = a.len() - 1;
        match a.last() {
            Act::Sent { at, ps, gens } => {
                let more = ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p));
                assert(pkts(h, a) =~= pkts(h, q) + more);
                lemma_count_add(pkts(h, q), more, k);
                assert forall|i: int, j: int| 0 <= i < j < more.len() && (#[trigger] more[i]).k == k implies (#[trigger] more[j]).k != k by {
                    assert(more[i].k == ps[i].kind && more[j].k == ps[j].kind);
                    assert(a[n]->Sent_ps[i].kind != a[n]->Sent_ps[j].kind);
                }
                lemma_count_one(more, k);
                if count_of(more, k) == 1 {
                    let i = choose|i: int| 0 <= i < more.len() && (#[trigger] more[i]).k == k;
                    assert(a[n]->Sent_ps[i].kind == k);
                    assert(a[n]->Sent_gens[i] == 0);
                    assert(ps[i].kind == k && gens[i] == 0);
                }
            },
            _ => {
                assert(pkts(h, a) =~= pkts(h, q));
            },
        }
    }
}

/// Acts that send nothing keep `flat`.
proof fn lemma_no_sent(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        sents(b) == sents(a),
    ensures
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Sent),
        sents(b.take(a.len() as int)) == sents(a),
    decreases b.len(),
{
    assert(b.take(a.len() as int) =~= a);
    if a.len() < b.len() {
        let q = b.drop_last();
        assert(a.is_prefix_of(q)) by {
            assert(a =~= q.take(a.len() as int));
        }
        lemma_sents_from(a, q);
        if b.last() is Sent {
            assert(sents(b).len() == sents(q).len() + 1);
            assert(false);
        }
        lemma_no_sent(a, q);
        assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Sent) by {
            if i < q.len() {
                assert(q[i] == b[i]);
            }
        }
    }
}

proof fn lemma_sents_from(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        sents(b).len() >= sents(a).len(),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(a.is_prefix_of(q)) by {
            assert(a =~= q.take(a.len() as int));
        }
        lemma_sents_from(a, q);
    }
}

/// `flat` of acts and of more, each of which is so.
proof fn lemma_flat_on(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        flat(a),
        forall|n: int, j: int|
            a.len() <= n < b.len() && b[n] is Sent && 0 <= j < b[n]->Sent_ps.len() && !((#[trigger] b[n]->Sent_ps[j]).kind is OneRtt) ==> (#[trigger] b[n])->Sent_gens[j] == 0,
    ensures
        flat(b),
{
    assert forall|n: int, j: int|
        0 <= n < b.len() && b[n] is Sent && 0 <= j < b[n]->Sent_ps.len() && !((#[trigger] b[n]->Sent_ps[j]).kind is OneRtt) implies (#[trigger] b[n])->Sent_gens[j] == 0 by {
        if n < a.len() {
            assert(a[n] == b[n]);
            assert(a[n]->Sent_ps[j] == b[n]->Sent_ps[j]);
        }
    }
}

/// The acts that a transmit gives a life are so.
#[verifier::spinoff_prover]
proof fn lemma_flat_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>)
    requires
        flat(a),
        sent_ok(old, c, now, new),
    ensures
        flat(a + sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, now, new))),
{
    let (n0, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let xs = sent_acts(n0, old.slots[c].q, new.slots[c].q, k, gs);
    let b = a + xs;
    assert(a.is_prefix_of(b)) by {
        assert(a =~= b.take(a.len() as int));
    }
    assert forall|n: int, j: int|
        a.len() <= n < b.len() && b[n] is Sent && 0 <= j < b[n]->Sent_ps.len() && !((#[trigger] b[n]->Sent_ps[j]).kind is OneRtt) implies (#[trigger] b[n])->Sent_gens[j] == 0 by {
        let i = n - a.len();
        assert(b[n] == xs[i]);
        let (chain, paths) = crate::recovered::chain_of(old, c, now, new);
        assert(sends_chain(old, c, now, new, chain, paths)) by {
            let (x, y) = choose|x: Seq<SpecQuicServer>, y: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, x, y);
            let z = (x, y);
            assert(sends_chain(old, c, now, new, z.0, z.1));
        }
        crate::sealed::lemma_chain_dgram(old, c, now, new, chain, paths, i);
        let ps = last_dgram(chain[i + 1]).packets;
        assert(b[n]->Sent_ps == ps);
        assert(gs[i] == crate::sealed::gens_from(chain[i], now, ps));
        assert(b[n]->Sent_gens == gs[i]);
    }
    lemma_flat_on(a, b);
}

/// Of every life of every view.
#[verifier::spinoff_prover]
proof fn lemma_flat_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() ==> flat((#[trigger] led_of(run, units, k).0.ls[j]).acts),
    decreases k,
{
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        lemma_flat_upto(h, cfg, run, units, i);
        let (old, u, new, w) = (run[i], units[i], run[k], led_of(run, units, i).0);
        lemma_led_told(h, cfg, run, units, i);
        lemma_lives_grow(h, cfg, run, units, i);
        let w2 = acts_next(old, u, new, w);
        let ls = led_of(run, units, k).0.ls;
        assert(ls.len() == w2.ls.len() && forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]).acts == w2.ls[j].acts) by {
            reveal(led_next);
        }
        lemma_flat_step(old, u, new, w, ls);
    }
}

/// One unit on: a transmit's datagrams are so, and no other unit sends.
#[verifier::spinoff_prover]
proof fn lemma_flat_step(old: SpecServer, u: Unit, new: SpecServer, w: World, ls: Seq<Life>)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        u is Transmit || crate::outs::logs_same(old, new),
        ls.len() == acts_next(old, u, new, w).ls.len(),
        forall|j: int| 0 <= j < ls.len() ==> (#[trigger] ls[j]).acts == acts_next(old, u, new, w).ls[j].acts,
        grows(w.ls, ls),
        forall|j: int| 0 <= j < w.ls.len() ==> flat((#[trigger] w.ls[j]).acts),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> flat((#[trigger] ls[j]).acts),
{
    let w2 = acts_next(old, u, new, w);
        if u is Transmit {
            crate::h3_told::lemma_moved(old, u, new, w);
            assert(w2 == sent_next(old, new, w, u->Transmit_slot, u->Transmit_now)) by {
                reveal(moved_next);
            }
            let (c, now) = (u->Transmit_slot, u->Transmit_now);
            assert forall|j: int| 0 <= j < ls.len() implies flat((#[trigger] ls[j]).acts) by {
                assert(ls[j].acts == w2.ls[j].acts);
                assert(flat(w.ls[j].acts));
                if j == w.who[c] {
                    assert(sent_ok(old, c, now, new));
                    lemma_flat_sent(old, c, now, new, w.ls[j].acts);
                }
            }
        } else {
            crate::numbers::lemma_unit_silent(old, u, new, w);
            assert forall|j: int| 0 <= j < ls.len() implies flat((#[trigger] ls[j]).acts) by {
                assert(ls[j].acts == w2.ls[j].acts);
                if j < w.ls.len() {
                    assert(flat(w.ls[j].acts));
                    assert(w.ls[j].acts.is_prefix_of(ls[j].acts));
                    assert(sents(w2.ls[j].acts) == sents(w.ls[j].acts));
                    lemma_no_sent(w.ls[j].acts, ls[j].acts);
                    lemma_flat_on(w.ls[j].acts, ls[j].acts);
                } else {
                    assert(sents(w2.ls[j].acts) == Seq::<Seq<SpecOutPacket>>::empty());
                    let e = Seq::<Act>::empty();
                    assert(e.is_prefix_of(ls[j].acts)) by {
                        assert(e =~= ls[j].acts.take(0));
                    }
                    assert(sents(e) =~= Seq::<Seq<SpecOutPacket>>::empty());
                    lemma_no_sent(e, ls[j].acts);
                    lemma_flat_on(e, ls[j].acts);
                }
            }
}
}

/// The lives of a view grow from those of the view before.
#[verifier::spinoff_prover]
proof fn lemma_lives_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        grows(led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls),
{
    crate::timely::lemma_adds(h, cfg, run, units, i);
    reveal(crate::timely::unit_adds);
}

// =====================================================================================================================
// The connection that had no number left
// =====================================================================================================================

/// The frames of the acts, those of an ACK among them, are of packets that the connection took.
proof fn lemma_acks_below(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, y: u64)
    requires
        took(h, a, rx),
        forall|n: int, x: quic::ack::SpecAck|
            0 <= n < rx.len() && rx[n].p.kind is OneRtt && #[trigger] rx[n].p.frames.contains(SpecFrame::Ack(x)) ==> x.largest <= y,
    ensures
        forall|m: int|
            0 <= m < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[m]).k is OneRtt ==> (frames_in(h, a)[m].f matches SpecFrame::Ack(x) ==> x.largest <= y),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        crate::closing_frame::lemma_took_last(h, a, rx);
        if a.last() is Opened {
            let r = rx.drop_last();
            assert forall|n: int, x: quic::ack::SpecAck|
                0 <= n < r.len() && r[n].p.kind is OneRtt && #[trigger] r[n].p.frames.contains(SpecFrame::Ack(x)) implies x.largest <= y by {
                assert(r[n] == rx[n]);
            }
            lemma_acks_below(h, q, r, y);
            let p = a.last()->Opened_p;
            assert(rx[rx.len() - 1].p == p);
            assert forall|m: int|
                0 <= m < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[m]).k is OneRtt implies (frames_in(h, a)[m].f matches SpecFrame::Ack(x) ==> x.largest <= y) by {
                let base = frames_in(h, q).len();
                if m < base {
                    assert(frames_in(h, a)[m] == frames_in(h, q)[m]);
                } else {
                    assert(frames_in(h, a)[m].f == p.frames[m - base]);
                    assert(frames_in(h, a)[m].k == p.kind);
                    if let SpecFrame::Ack(x) = frames_in(h, a)[m].f {
                        assert(rx[rx.len() - 1].p.frames.contains(SpecFrame::Ack(x)));
                    }
                }
            }
        } else {
            lemma_acks_below(h, q, rx, y);
            assert(frames_in(h, a) =~= frames_in(h, q));
        }
    }
}

proof fn lemma_top_below(fs: Seq<Fr>, y: u64)
    requires
        forall|m: int| 0 <= m < fs.len() && (#[trigger] fs[m]).k is OneRtt ==> (fs[m].f matches SpecFrame::Ack(x) ==> x.largest <= y),
    ensures
        top_named(fs, PacketKind::OneRtt) matches Some(t) ==> t <= y,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let p = fs.drop_last();
        assert forall|m: int| 0 <= m < p.len() && (#[trigger] p[m]).k is OneRtt implies (p[m].f matches SpecFrame::Ack(x) ==> x.largest <= y) by {
            assert(p[m] == fs[m]);
        }
        lemma_top_below(p, y);
        assert(fs[fs.len() - 1] == fs.last());
    }
}

/// The packets of `k` are numbered from 0 on: those past `top` are all but `top + 1` of them at most.
proof fn lemma_past(s: Seq<Pkt>, k: PacketKind, top: Option<u64>, f: spec_fn(Pkt) -> bool)
    requires
        forall|i: int| 0 <= i < nums(s, k).len() ==> #[trigger] nums(s, k)[i] == i,
        forall|x: Pkt| #[trigger] f(x) == (x.k == k && !(top matches Some(n) && n >= x.pn)),
    ensures
        s.filter(f).len() + (match top {
            Some(t) => t + 1,
            None => 0,
        }) >= nums(s, k).len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let p = s.drop_last();
        if s.last().k == k {
            assert(nums(s, k) == nums(p, k).push(s.last().pn));
            assert forall|i: int| 0 <= i < nums(p, k).len() implies #[trigger] nums(p, k)[i] == i by {
                assert(nums(s, k)[i] == nums(p, k)[i]);
            }
            assert(nums(s, k)[nums(p, k).len() as int] == s.last().pn);
        } else {
            assert(nums(s, k) == nums(p, k));
        }
        lemma_past(p, k, top, f);
    }
}

/// A connection open and with no number left for space `k` had acts that `master::spent` says it of.
#[verifier::spinoff_prover]
proof fn lemma_dry_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecConn, q: SpecConn, k: PacketKind)
    requires
        conn_inv(p),
        quic::conn::conn_ld_ok(p),
        numbered(p),
        p.v_phase_spec() is Open,
        p.v_no_pn(k),
        q.rx_log == p.rx_log,
        q.out_log == p.out_log,
        logs_as(h, a, q),
        !(k is OneRtt) ==> !space_done(h, cfg, l, a, k),
        flat(a),
        one_each(a),
    ensures
        spent(h, cfg, l, a),
{
    let v = p.v_sent(k);
    let next = v.next_pn_spec();
    let ps = pkts(h, a);
    assert(sents(a) == p.out_log.map_values(|d: SpecOutDatagram| d.packets)) by {
        reveal(logs_as);
        lemma_unfold_v_out_log(q);
    }
    assert(nums(ps, k) == quic::conn::log_pns(p.out_log, k)) by {
        crate::numbers::lemma_acts_nums(h, a, k);
        crate::numbers::lemma_log_nums(p.out_log, k);
    }
    assert(quic::conn::pns_built(quic::conn::log_pns(p.out_log, k), 0, next)) by {
        reveal(numbered);
        lemma_unfold_v_phase_spec(p);
    }
    crate::numbers::lemma_count_nums(ps, k);
    assert(count_of(ps, k) == next);
    assert(pow2(31) == 0x8000_0000 && pow2(32) == 0x1_0000_0000) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
    lemma_unfold_v_no_pn(p, k);
    if !(k is OneRtt) {
        assert(count_of(ps, k) >= conf_limit());
        lemma_sealed_count(h, a, k);
        assert(sealed(a, k, 0) >= conf_limit());
    } else if next >= quic::codes::PN_MAX {
        assert(count_of(ps, PacketKind::OneRtt) >= PN_MAX);
    } else {
        assert(!quic::pn::pn_len_ok(next, v.largest_acked_spec(), 4));
        let fs = frames_in(h, a);
        let top = top_named(fs, k);
        lemma_top_acked(h, a, p, q);
        assert(next - (match top {
            Some(t) => t as int,
            None => 0,
        }) >= 0x8000_0000);
        let f = |x: Pkt| x.k == k && !(top_named(frames_in(h, a), k) matches Some(n) && n >= x.pn);
        assert forall|i: int| 0 <= i < nums(ps, k).len() implies #[trigger] nums(ps, k)[i] == i by {
            assert(quic::conn::log_pns(p.out_log, k)[i] == 0 + i);
        }
        lemma_past(ps, k, top, f);
        assert(sent_since_ack(h, a, k) == ps.filter(f).len());
        assert(untold(h, a, k));
        assert(!space_done(h, cfg, l, a, k));
    }
}

/// The largest number that loss recovery took as acknowledged is no less than any that the acts' ACK frames name.
#[verifier::spinoff_prover]
proof fn lemma_top_acked(h: Seq<Ev>, a: Seq<Act>, p: SpecConn, q: SpecConn)
    requires
        conn_inv(p),
        quic::conn::conn_ld_ok(p),
        p.v_phase_spec() is Open,
        q.rx_log == p.rx_log,
        logs_as(h, a, q),
    ensures
        top_named(frames_in(h, a), PacketKind::OneRtt) matches Some(t) ==> (p.v_sent(PacketKind::OneRtt).largest_acked_spec() matches Some(y) && t <= y),
{
    let o = PacketKind::OneRtt;
    let rx = p.rx_log;
    assert(took(h, a, rx)) by {
        reveal(logs_as);
    }
    assert(quic::api_spec::ld_acked::acks_named(p));
    let la = p.v_sent(o).largest_acked_spec();
    let y = match la {
        Some(y) => y,
        None => 0,
    };
    assert forall|n: int, x: quic::ack::SpecAck|
        0 <= n < rx.len() && rx[n].p.kind is OneRtt && #[trigger] rx[n].p.frames.contains(SpecFrame::Ack(x)) implies x.largest <= y && la is Some by {
        quic::api_spec::ld_acked::theorem_acked_all_rfc9001_6_1(p, n, x);
    }
    lemma_acks_below(h, a, rx, y);
    lemma_top_below(frames_in(h, a), y);
    if la is None && top_named(frames_in(h, a), o) is Some {
        assert forall|n: int, x: quic::ack::SpecAck|
            0 <= n < rx.len() && rx[n].p.kind is OneRtt implies !#[trigger] rx[n].p.frames.contains(SpecFrame::Ack(x)) by {
            if rx[n].p.frames.contains(SpecFrame::Ack(x)) {
                assert(la is Some);
            }
        }
        lemma_no_acks(h, a, rx);
    }
}

proof fn lemma_no_acks(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>)
    requires
        took(h, a, rx),
        forall|n: int, x: quic::ack::SpecAck| 0 <= n < rx.len() && rx[n].p.kind is OneRtt ==> !#[trigger] rx[n].p.frames.contains(SpecFrame::Ack(x)),
    ensures
        top_named(frames_in(h, a), PacketKind::OneRtt) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        crate::closing_frame::lemma_took_last(h, a, rx);
        let fs = frames_in(h, a);
        if a.last() is Opened {
            let r = rx.drop_last();
            assert forall|n: int, x: quic::ack::SpecAck| 0 <= n < r.len() && r[n].p.kind is OneRtt implies !#[trigger] r[n].p.frames.contains(SpecFrame::Ack(x)) by {
                assert(r[n] == rx[n]);
            }
            lemma_no_acks(h, q, r);
            let p = a.last()->Opened_p;
            assert(rx[rx.len() - 1].p == p);
            let base = frames_in(h, q);
            assert(fs.len() == base.len() + p.frames.len());
            assert forall|m: int| base.len() <= m < fs.len() && (#[trigger] fs[m]).k is OneRtt implies !(fs[m].f is Ack) by {
                assert(fs[m].f == p.frames[m - base.len()]);
                assert(fs[m].k == p.kind);
                if let SpecFrame::Ack(x) = fs[m].f {
                    assert(rx[rx.len() - 1].p.frames.contains(SpecFrame::Ack(x)));
                }
            }
            assert(fs.take(base.len() as int) =~= base);
            lemma_top_kept(fs, base.len() as int);
        } else {
            lemma_no_acks(h, q, rx);
            assert(frames_in(h, a) =~= frames_in(h, q));
        }
    }
}

proof fn lemma_top_kept(fs: Seq<Fr>, n: int)
    requires
        0 <= n <= fs.len(),
        forall|m: int| n <= m < fs.len() && (#[trigger] fs[m]).k is OneRtt ==> !(fs[m].f is Ack),
    ensures
        top_named(fs, PacketKind::OneRtt) == top_named(fs.take(n), PacketKind::OneRtt),
    decreases fs.len(),
{
    if n == fs.len() {
        assert(fs.take(n) =~= fs);
    } else {
        let p = fs.drop_last();
        assert forall|m: int| n <= m < p.len() && (#[trigger] p[m]).k is OneRtt implies !(p[m].f is Ack) by {
            assert(p[m] == fs[m]);
        }
        lemma_top_kept(p, n);
        assert(p.take(n) =~= fs.take(n));
        assert(fs[fs.len() - 1] == fs.last());
    }
}

// =====================================================================================================================
// The unit that closed an open connection for good
// =====================================================================================================================

/// The connection `q`, reached from the open `p`, that found space `k` of it with no number left: what it keeps of `p`.
#[verifier::opaque]
pub open spec fn dried(p: SpecQuicServer, q: SpecQuicServer, x: SpecQuicServer, k: PacketKind) -> bool {
    let c = x.h3s.conn;
    &&& c.v_phase_spec() is Open && conn_inv(c) && quic::conn::conn_ld_ok(c) && numbered(c)
    &&& c.rx_log == q.h3s.conn.rx_log && c.out_log == q.h3s.conn.out_log
    &&& c.v_no_pn(k)
    &&& !(k is OneRtt) ==> p.h3s.conn.v_live(k) && !behind(p, k)
    &&& q.log == p.log
}

/// The chain of a transmit that ends Closed stays open until its last poll: one that is closing is never closed for its numbers.
#[verifier::spinoff_prover]
proof fn lemma_dry_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Closed,
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        chain[m].h3s.conn.v_phase_spec() is Open,
        chain[m].h3s.conn.rx_log == chain[0].h3s.conn.rx_log,
        chain[m].log == chain[0].log,
        forall|k: PacketKind| #[trigger] chain[m].h3s.conn.v_live(k) == chain[0].h3s.conn.v_live(k),
    decreases m,
{
    let count = new.hist.len() - old.hist.len();
    if m > 0 {
        lemma_dry_chain(old, c, now, new, chain, paths, m - 1);
        let (x, y) = (chain[m - 1], chain[m]);
        let b = new.hist[old.hist.len() + m - 1]->Sent_bytes;
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, m - 1));
        assert(transmit_step(x, now, y, Some(paths[m - 1]), b));
        lemma_over_transmit(x, now, y, Some(paths[m - 1]), b);
        lemma_dry_transmit(x, now, y, Some(paths[m - 1]), b);
        crate::sealed::lemma_chain_dgram(old, c, now, new, chain, paths, m - 1);
        if !(y.h3s.conn.v_phase_spec() is Open) {
            assert(!(y.h3s.conn.v_phase_spec() is Closed)) by {
                reveal(quictls::ends::call_over);
            }
            lemma_stays_unclosed(old, c, now, new, chain, paths, m, count + 1);
            assert(chain.last() == chain[count + 1]);
            assert(false);
        }
    }
}

/// A connection of the chain neither open nor Closed is not Closed later either.
proof fn lemma_stays_unclosed(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        0 <= m <= i <= new.hist.len() - old.hist.len() + 1,
        !(chain[m].h3s.conn.v_phase_spec() is Open),
        !(chain[m].h3s.conn.v_phase_spec() is Closed),
    ensures
        !(chain[i].h3s.conn.v_phase_spec() is Open),
        !(chain[i].h3s.conn.v_phase_spec() is Closed),
    decreases i,
{
    if m < i {
        lemma_stays_unclosed(old, c, now, new, chain, paths, m, i - 1);
        let count = new.hist.len() - old.hist.len();
        let (x, y) = (chain[i - 1], chain[i]);
        if i <= count {
            let b = new.hist[old.hist.len() + i - 1]->Sent_bytes;
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            lemma_over_transmit(x, now, y, Some(paths[i - 1]), b);
        } else {
            assert(chain.last() == chain[count + 1]);
            if !(count > 0 && chain[count + 1] == chain[count]) {
                lemma_over_transmit(x, now, y, None, Seq::empty());
            }
        }
        reveal(quictls::ends::call_over);
        assert(y.h3s.conn.rx_log == x.h3s.conn.rx_log);
    }
}

/// `transmit` of an open connection that leaves it closed for good with no close sent: it had no number left.
#[verifier::spinoff_prover]
proof fn lemma_dried_sent(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> (r: (SpecQuicServer, PacketKind))
    requires
        sent_ok(old, c, now, new),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Closed,
    ensures
        dried(old.slots[c].q, new.slots[c].q, r.0, r.1),
{
    reveal(dried);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let count = new.hist.len() - old.hist.len();
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_dry_chain(old, c, now, new, chain, paths, count);
    let x = chain[count];
    assert(chain[0] == p);
    assert(chain.last() == chain[count + 1]);
    assert(q == chain[count + 1]);
    if count > 0 && chain[count + 1] == chain[count] {
        assert(false);
    }
    assert(transmit_step(x, now, q, None, Seq::empty()));
    lemma_dry_transmit(x, now, q, None, Seq::empty());
    lemma_over_transmit(x, now, q, None, Seq::empty());
    quictls::qsg::sends::lemma_sent_transmit(x, now, q, None, Seq::empty());
    let k = choose|k: PacketKind| #[trigger] x.h3s.conn.v_no_pn(k) && (!(k is OneRtt) ==> x.h3s.conn.v_live(k));
    lemma_unfold_v_out_log(x.h3s.conn);
    lemma_unfold_v_out_log(q.h3s.conn);
    assert(q.log == p.log) by {
        lemma_log_last(old, c, now, new, chain, paths);
    }
    if !(k is OneRtt) {
        assert(p.h3s.conn.v_live(k));
        lemma_dry_first(old, c, now, new, chain, paths);
        assert(!behind(p, k));
    }
    (x, k)
}

/// No poll of a chain calls TLS.
proof fn lemma_log_last(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
    ensures
        new.slots[c].q.log == old.slots[c].q.log,
{
    let count = new.hist.len() - old.hist.len();
    assert(chain.last() == chain[count + 1]);
    if count > 0 {
        crate::sealed::lemma_chain_dgram(old, c, now, new, chain, paths, count - 1);
    }
    if !(count > 0 && chain[count + 1] == chain[count]) {
        lemma_transmit_log(chain[count], now, chain[count + 1], None, Seq::empty());
    } else {
        assert(chain[count + 1] == chain[count]);
    }
}

/// The open connection the chain began with had no space in use behind it.
proof fn lemma_dry_first(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
    ensures
        quictls::api_spec::qs_nums::live_ahead(old.slots[c].q),
{
    let count = new.hist.len() - old.hist.len();
    assert(chain[0] == old.slots[c].q);
    if count > 0 {
        let b = new.hist[old.hist.len() as int]->Sent_bytes;
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, 0));
        lemma_dry_transmit(chain[0], now, chain[1], Some(paths[0]), b);
    } else {
        assert(chain.last() == chain[count + 1]);
        lemma_dry_transmit(chain[0], now, chain[1], None, Seq::empty());
    }
}

/// The other units close an open connection for good only by its timer, or by a packet that retired the last connection ID.
#[verifier::spinoff_prover]
proof fn lemma_dried(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (r: (SpecQuicServer, PacketKind))
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(new.slots[c].q.h3s.conn) || !quictls::resets::last_retires(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
        !times_out(old, u, new, c),
    ensures
        dried(old.slots[c].q, new.slots[c].q, r.0, r.1),
{
    match u {
        Unit::Transmit { slot, now } => {
            if slot == c {
                assert(sent_ok(old, c, now, new));
                lemma_dried_sent(old, c, now, new)
            } else {
                assert(new.slots[c] == old.slots[c]);
                assert(false);
                arbitrary()
            }
        },
        _ => {
            lemma_dried_other(old, u, new, c);
            assert(false);
            arbitrary()
        },
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_dried_other(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !(u is Transmit),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(new.slots[c].q.h3s.conn) || !quictls::resets::last_retires(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
        !times_out(old, u, new, c),
    ensures
        false,
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            match shell_route(old, d, from) {
                SpecRoute::Existing(e) => {
                    if e == c && delivered(old, c, d, from, now, rnd, new) {
                        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                        lemma_over_receive(p, d, path, now, rnd, q, ev);
                    }
                },
                SpecRoute::Reset(e) => {
                    if e == c {
                        let t = d.subrange(d.len() - 16, d.len() as int);
                        let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(p, t, now, q, ev);
                        lemma_over_reset(p, t, now, q, ev);
                    }
                },
                SpecRoute::NewInitial => {
                    assert(new.slots[c] == old.slots[c]);
                },
                _ => {},
            }
        },
        Unit::Told { c: e, d, from, now } => {
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(p, t, now, q, ev);
                lemma_over_reset(p, t, now, q, ev);
            }
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_over_timeout(p, now, rnd.conn, q, ev);
                assert(timer_alone(p.h3s.conn, now));
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
                pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_over_pump(p, now, rnd, q, ev, prog);
            }
        },
        Unit::Slot { c: e } => {
            if e == c {
                assert(quictls::api::qs_end_step(p, q, old.last_now) || quictls::shut::still_call(p, q));
                quictls::ends::lemma_over_still(p, q, old.last_now);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(p, end, now, q));
                assert(quictls::api::qs_end_step(p, q, now) || quictls::shut::still_call(p, q));
                quictls::ends::lemma_over_still(p, q, now);
            }
        },
        _ => {},
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// The logs' reasons at a view are its acts'.
proof fn lemma_logs_told(h: Seq<Ev>, a: Seq<Act>, at: int, c: SpecConn)
    requires
        logs_as(h, a, c),
        0 <= at <= h.len(),
        closed_sent(c) || peer_end(c) || token_came(h, a, at),
        !retire_end(c),
    ensures
        told_end(h, a, at),
{
    if closed_sent(c) {
        lemma_closed_told(h, a, c);
    } else if peer_end(c) {
        lemma_peer_told(h, a, c);
    }
}

/// And so at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_view_logs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            let q = run[i].slots[c].q.h3s.conn;
            &&& logs_as(h, a, q)
            &&& (closed_sent(q) || peer_end(q) || tok_since(run, units, i, c)) && !retire_end(q) ==> told_end(h, a, run[i].hist.len() as int)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let (s, w) = (run[i], led_of(run, units, i).0);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    lemma_views(h, cfg, run, units);
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    lemma_view_told(h, cfg, run, units, i, c);
    lemma_logs_as(h, s, l, q);
    let v = q.h3s.conn;
    crate::gone_told::lemma_tok_came(h, cfg, run, units, i, c);
    if (closed_sent(v) || peer_end(v) || tok_since(run, units, i, c)) && !retire_end(v) {
        assert(s.hist =~= h.take(s.hist.len() as int));
        lemma_logs_told(h, l.acts, s.hist.len() as int, v);
    }
}

/// Acts that only grew by closes work on nothing.
proof fn lemma_nothing_works(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        forall|n: int| a.len() <= n < b.len() ==> !live_act(#[trigger] b[n]),
    ensures
        !works_on(b, a.len() as int),
{
    if works_on(b, a.len() as int) {
        let n = choose|n: int| a.len() <= n < b.len() && #[trigger] live_act(b[n]);
        assert(!live_act(b[n]));
    }
}

/// The acts at a later view of a life that was not open take nothing in and send only closes.
#[verifier::spinoff_prover]
proof fn lemma_shut_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, b) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
            &&& a.is_prefix_of(b)
            &&& forall|n: int| a.len() <= n < b.len() ==> !is_rx(#[trigger] b[n])
            &&& !works_on(b, a.len() as int)
        }),
{
    lemma_shut_who(h, cfg, run, units, ls, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (a, b) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
    lemma_shut_deaf(h, cfg, run, units, ls, i, c, j);
    lemma_nothing_works(a, b);
}

/// Its life is the same, and only grows.
#[verifier::spinoff_prover]
proof fn lemma_shut_who(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& 0 <= j < led_of(run, units, i).0.ls.len()
            &&& j < led_of(run, units, i + 1).0.ls.len()
            &&& led_of(run, units, i).0.ls[j].acts.is_prefix_of(led_of(run, units, i + 1).0.ls[j].acts)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    assert(stays(run, c, i, i + 1));
    lemma_who_back(h, cfg, run, units, i, i + 1, c);
    let j = led_of(run, units, i).0.who[c];
    lemma_lives_grow(h, cfg, run, units, i);
    assert(life_grows(led_of(run, units, i).0.ls[j], led_of(run, units, i + 1).0.ls[j]));
}

/// Its whole life takes nothing in past that view (`over::lemma_over`).
#[verifier::spinoff_prover]
proof fn lemma_over_dead(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i <= units.len(),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
    ensures
        forall|n: int| led_of(run, units, i).0.ls[j].acts.len() <= n < ls[j].acts.len() ==> !is_rx(#[trigger] ls[j].acts[n]) && !live_act(ls[j].acts[n]),
{
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    crate::over::lemma_over(h, cfg, run, units, ls, i, c, j);
    let z = ls[j].acts;
    let m = led_of(run, units, i).0.ls[j].acts.len() as int;
    assert(crate::over::over_since(ls[j], m));
    assert forall|n: int| m <= n < z.len() implies !is_rx(#[trigger] z[n]) && !live_act(z[n]) by {
        assert(!is_rx(ls[j].acts[n]));
    }
}

/// A view's acts are the first of the whole life's.
#[verifier::spinoff_prover]
proof fn lemma_acts_within(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        0 <= j < ls.len(),
        led_of(run, units, i).0.ls[j].acts.len() <= ls[j].acts.len(),
        forall|n: int| 0 <= n < led_of(run, units, i).0.ls[j].acts.len() ==> #[trigger] led_of(run, units, i).0.ls[j].acts[n] == ls[j].acts[n],
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    crate::received::lemma_lives_then(h, cfg, run, units, ls, i, j);
    assert(life_grows(led_of(run, units, i).0.ls[j], ls[j]));
}

/// And what it adds takes nothing in.
#[verifier::spinoff_prover]
proof fn lemma_shut_deaf(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        led_of(run, units, i).0.ls[j].acts.is_prefix_of(led_of(run, units, i + 1).0.ls[j].acts),
    ensures
        forall|n: int| led_of(run, units, i).0.ls[j].acts.len() <= n < led_of(run, units, i + 1).0.ls[j].acts.len() ==> !is_rx(
            #[trigger] led_of(run, units, i + 1).0.ls[j].acts[n]) && !live_act(led_of(run, units, i + 1).0.ls[j].acts[n]),
{
    lemma_over_dead(h, cfg, run, units, ls, i, c, j);
    lemma_acts_within(h, cfg, run, units, ls, i + 1, j);
    let (a, b) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
    let z = ls[j].acts;
    assert forall|n: int| a.len() <= n < b.len() implies !is_rx(#[trigger] b[n]) && !live_act(b[n]) by {
        assert(b[n] == z[n]);
        assert(!is_rx(z[n]) && !live_act(z[n]));
    }
}

/// What `lemma_dry_spent` asks of the datagrams of life `j` at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_view_dgrams(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        flat(led_of(run, units, i).0.ls[j].acts),
        one_each(led_of(run, units, i).0.ls[j].acts),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_flat_upto(h, cfg, run, units, i);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, i, j);
    let a = led_of(run, units, i).0.ls[j].acts;
    crate::sent_known::lemma_dgrams_known(h, cfg, run, units, ls, j);
    lemma_one_each(h, cfg, ls[j], a);
}

/// The open connection that had no number left, one unit ago: the acts are as `master::spent` says.
#[verifier::spinoff_prover]
proof fn lemma_dried_spent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, x: SpecQuicServer, k: PacketKind)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        dried(run[i].slots[c].q, run[i + 1].slots[c].q, x, k),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c),
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            spent(h, cfg, ls[j], led_of(run, units, i + 1).0.ls[j].acts)
        }),
{
    hide(conn_inv);
    reveal(dried);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(stays(run, c, i + 1, i + 1));
    lemma_who_back(h, cfg, run, units, i + 1, i + 1, c);
    let j = led_of(run, units, i + 1).0.who[c];
    lemma_view_logs(h, cfg, run, units, ls, i + 1, c);
    lemma_view_dgrams(h, cfg, run, units, ls, i + 1, j);
    let a = led_of(run, units, i + 1).0.ls[j].acts;
    let (p, q) = (run[i].slots[c].q, run[i + 1].slots[c].q);
    if !(k is OneRtt) {
        lemma_in_use_still(h, cfg, run, units, ls, i, c, k);
    }
    lemma_dry_spent(h, cfg, ls[j], a, x.h3s.conn, q.h3s.conn, k);
}

/// A space that the connection had in use, and not behind it, is not done with by the acts.
#[verifier::spinoff_prover]
proof fn lemma_in_use_still(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, k: PacketKind)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i + 1].slots[c].q.log == run[i].slots[c].q.log,
        !(k is OneRtt),
        !behind(run[i].slots[c].q, k),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c),
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            !space_done(h, cfg, ls[j], led_of(run, units, i + 1).0.ls[j].acts, k)
        }),
{
    hide(quictls::api_spec::qs_tls::tls_fold);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    assert(stays(run, c, i, i + 1));
    lemma_who_back(h, cfg, run, units, i, i + 1, c);
    let j = led_of(run, units, i).0.who[c];
    lemma_lives_grow(h, cfg, run, units, i);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, i + 1, j);
    lemma_views(h, cfg, run, units);
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    lemma_views(h, cfg, run, units);
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    crate::compose::lemma_run_cfg(h, cfg, run, units, i);
    crate::compose::lemma_run_cfg(h, cfg, run, units, i + 1);
    crate::excused_run::lemma_view_known(h, cfg, run, units, i, c);
    crate::excused_run::lemma_view_known(h, cfg, run, units, i + 1, c);
    let (p, q) = (run[i].slots[c].q, run[i + 1].slots[c].q);
    let (l0, l1) = (led_of(run, units, i).0.ls[j], led_of(run, units, i + 1).0.ls[j]);
    let l = ls[j];
    let a = l1.acts;
    assert(slot_told(h, cfg, l0, p) && slot_told(h, cfg, l1, q)) by {
        reveal(crate::excused_run::view_known);
    }
    assert(p.tls.cfg == cfg.chains && p.tls.tp == l.tp);
    assert(told_by(h, cfg.chains, l1, p.log));
    crate::ran::lemma_tls_told(h, cfg, l1, p.log);
    crate::sealed::lemma_tls_life(h, cfg, l1, l, a);
    assert(norm(raw(h, a)) == norm(p.log)) by {
        reveal(told_by);
    }
    crate::heard_fold::lemma_in_use(h, cfg, l, a, p.log, k);
}

proof fn lemma_one_each(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        crate::sent_known::dgrams_known(h, cfg, l),
        a.is_prefix_of(l.acts),
    ensures
        one_each(a),
{
    reveal(crate::sent_known::dgrams_known);
    reveal(crate::sent_known::dgram_known);
    assert forall|n: int, i: int, j: int|
        0 <= n < a.len() && (#[trigger] a[n]) is Sent && 0 <= i < j < a[n]->Sent_ps.len() implies (#[trigger] a[n]->Sent_ps[i]).kind
            != (#[trigger] a[n]->Sent_ps[j]).kind by {
        assert(a[n] == l.acts[n]);
        let ps = a[n]->Sent_ps;
        assert(crate::sent_known::dgram_known(h, cfg, l, l.acts.take(n), a[n]->Sent_at, ps));
        assert(ps[i].kind != ps[j].kind);
    }
}

/// With no reason its logs show, a connection closed for good had no number left.
#[verifier::spinoff_prover]
proof fn lemma_dry_out(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !held_since(run, units, i, c),
        !timed_since(run, units, i, c),
        !closed_sent(run[i].slots[c].q.h3s.conn),
        !peer_end(run[i].slots[c].q.h3s.conn),
        !tok_since(run, units, i, c),
        !retire_end(run[i].slots[c].q.h3s.conn),
    ensures
        numbers_out(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let q = run[i].slots[c].q.h3s.conn;
    let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
    lemma_view_logs(h, cfg, run, units, ls, i, c);
    crate::over_why::lemma_state(h, cfg, run, units, ls, i, c);
    crate::over_why::lemma_clock_short(h, cfg, run, units, ls, i);
    assert(spent_all(q.out_log));
    lemma_unfold_v_out_log(q);
    assert(sents(a) == q.out_log.map_values(|d: SpecOutDatagram| d.packets)) by {
        reveal(logs_as);
    }
    lemma_spent_acts(h, a, q.out_log);
}

/// A connection that was open, and the unit that closed it for good gave it no reason its logs show: its numbers.
#[verifier::spinoff_prover]
pub proof fn lemma_dry_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !closed_sent(run[m + 1].slots[c].q.h3s.conn),
        !retire_end(run[m + 1].slots[c].q.h3s.conn),
        !times_out(run[m], units[m], run[m + 1], c),
    ensures
        led_of(run, units, m + 1).0.who.contains_key(c),
        ({
            let j = led_of(run, units, m + 1).0.who[c];
            spent(h, cfg, ls[j], led_of(run, units, m + 1).0.ls[j].acts)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    lemma_views(h, cfg, run, units);
    lemma_run_at(h, cfg, run, units, m);
    let (x, k) = lemma_dried(old, u, new, c);
    lemma_dried_spent(h, cfg, run, units, ls, m, c, x, k);
}

/// A unit that took an open connection straight to Closed, no timer's and no packet's that retired the last ID, found its numbers used
/// up: its acts have that many packets, at that view and at every later one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_dry_ender(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ls),
        0 <= m < i <= units.len(),
        stays(run, c, m, i),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !times_out(run[m], units[m], run[m + 1], c),
        !(quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) && quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn)),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        numbers_out(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
        spent(h, cfg, ls[led_of(run, units, i).0.who[c]], led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
    decreases i,
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    if i == m + 1 {
        assert(run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c));
        lemma_dry_at(h, cfg, run, units, ls, m, c);
    } else {
        let v = i - 1;
        assert(stays(run, c, m, v));
        lemma_dry_ender(h, cfg, run, units, ls, m, v, c);
        assert(run[v].slots.contains_key(c) && run[i].slots.contains_key(c));
        lemma_dry_step(h, cfg, run, units, ls, v, c);
    }
}

/// ... and it keeps them over one unit more.
#[verifier::spinoff_prover]
proof fn lemma_dry_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, v: int, c: ConnId)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ls),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= v < units.len(),
        run[v].slots.contains_key(c) && run[v + 1].slots.contains_key(c),
        led_of(run, units, v).0.who.contains_key(c),
        run[v].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        numbers_out(h, led_of(run, units, v).0.ls[led_of(run, units, v).0.who[c]].acts),
        spent(h, cfg, ls[led_of(run, units, v).0.who[c]], led_of(run, units, v).0.ls[led_of(run, units, v).0.who[c]].acts),
    ensures
        led_of(run, units, v + 1).0.who.contains_key(c),
        run[v + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        numbers_out(h, led_of(run, units, v + 1).0.ls[led_of(run, units, v + 1).0.who[c]].acts),
        spent(h, cfg, ls[led_of(run, units, v + 1).0.who[c]], led_of(run, units, v + 1).0.ls[led_of(run, units, v + 1).0.who[c]].acts),
{
    let i = v + 1;
    lemma_views(h, cfg, run, units);
    lemma_run_at(h, cfg, run, units, v);
    crate::drain_told::lemma_unit_as(run[v], units[v], run[i], c);
    lemma_shut_on(h, cfg, run, units, ls, v, c);
    let j = led_of(run, units, v).0.who[c];
    crate::named::lemma_later(h, cfg, run, units, v, i);
    lemma_dry_on(h, cfg, ls[j], ls[j], led_of(run, units, v).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts, run[v].hist.len() as int,
        run[i].hist.len() as int);
}

/// At the view after that unit.
#[verifier::spinoff_prover]
proof fn lemma_dry_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ls),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !times_out(run[m], units[m], run[m + 1], c),
        !(quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) && quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn)),
    ensures
        led_of(run, units, m + 1).0.who.contains_key(c),
        numbers_out(h, led_of(run, units, m + 1).0.ls[led_of(run, units, m + 1).0.who[c]].acts),
        spent(h, cfg, ls[led_of(run, units, m + 1).0.who[c]], led_of(run, units, m + 1).0.ls[led_of(run, units, m + 1).0.who[c]].acts),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_views(h, cfg, run, units);
    lemma_run_at(h, cfg, run, units, m);
    let (x, k) = lemma_dried(run[m], units[m], run[m + 1], c);
    lemma_dried_spent(h, cfg, run, units, ls, m, c, x, k);
    let q = run[m + 1].slots[c].q.h3s.conn;
    assert(spent_all(q.out_log)) by {
        reveal(dried);
        quic::api_spec::numbered::lemma_no_pn_count(x.h3s.conn, k);
    }
    lemma_who_back(h, cfg, run, units, m + 1, m + 1, c);
    lemma_view_logs(h, cfg, run, units, ls, m + 1, c);
    let a = led_of(run, units, m + 1).0.ls[led_of(run, units, m + 1).0.who[c]].acts;
    lemma_unfold_v_out_log(q);
    assert(sents(a) == q.out_log.map_values(|d: SpecOutDatagram| d.packets)) by {
        reveal(logs_as);
    }
    lemma_spent_acts(h, a, q.out_log);
}

/// Unit `m` of a run is a turn of the server's.
proof fn lemma_run_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
    ensures
        unit_ok(run[m], units[m], run[m + 1]),
        unit_turn(run[m], units[m]),
{
}

/// A slot closed for good was there the view before: a connection is accepted open, or closed by what retired its IDs.
#[verifier::spinoff_prover]
proof fn lemma_dry_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(run[m + 1].slots[c].q.h3s.conn),
    ensures
        run[m].slots.contains_key(c),
{
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    lemma_run_at(h, cfg, run, units, m);
    if !old.slots.contains_key(c) {
        let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        let c0 = lemma_over_accept(d, 0, now, r, tp, new.slots[c].q, ev);
        assert(retire_end(new.slots[c].q.h3s.conn));
    }
}

/// And one that was not open the view before had its reasons then.
#[verifier::spinoff_prover]
proof fn lemma_dry_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Draining || run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        numbers_out(h, led_of(run, units, m + 1).0.ls[led_of(run, units, m + 1).0.who[c]].acts),
        !retire_end(run[m].slots[c].q.h3s.conn),
    ensures
        led_of(run, units, m + 1).0.who.contains_key(c),
        ({
            let j = led_of(run, units, m + 1).0.who[c];
            &&& dry_told(h, cfg, ls[j], led_of(run, units, m + 1).0.ls[j].acts, run[m + 1].hist.len() as int)
            &&& dry_told_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, m + 1).0.ls[j].acts, run[m + 1].hist.len() as int)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_shut_on(h, cfg, run, units, ls, m, c);
    let j = led_of(run, units, m).0.who[c];
    let a0 = led_of(run, units, m).0.ls[j].acts;
    let a = led_of(run, units, m + 1).0.ls[j].acts;
    crate::named::lemma_later(h, cfg, run, units, m, m + 1);
    lemma_shut_there(h, cfg, run, units, ls, m, c);
    lemma_dry_on(h, cfg, ls[j], whole(run, units, ls)[j], a0, a, run[m].hist.len() as int, run[m + 1].hist.len() as int);
}

/// ... which had them there: the client's close, or a close of ours, with its reason (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_shut_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Draining || run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        led_of(run, units, m).0.who.contains_key(c),
        !retire_end(run[m].slots[c].q.h3s.conn),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let a0 = led_of(run, units, m).0.ls[j].acts;
            ||| told_end(h, a0, run[m].hist.len() as int)
            ||| shut_said(h, cfg, ls[j], a0) && said_moved(h, cfg, ls[j], whole(run, units, ls)[j], a0)
        }),
{
    crate::over_why::lemma_state(h, cfg, run, units, ls, m, c);
    let p = run[m].slots[c].q.h3s.conn;
    if p.v_phase_spec() is Draining || closed_sent(p) {
        assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
            reveal(run_told);
        }
        lemma_view_logs(h, cfg, run, units, ls, m, c);
    } else {
        lemma_closing_said(h, cfg, run, units, ls, m, c);
    }
}

/// A closing connection's reason is one its acts show, and the whole life's too (split off for the rlimit).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_closing_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[m].slots[c].q.h3s.conn.v_closes() == 0,
        led_of(run, units, m).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let a0 = led_of(run, units, m).0.ls[j].acts;
            &&& shut_said(h, cfg, ls[j], a0)
            &&& said_moved(h, cfg, ls[j], whole(run, units, ls)[j], a0)
        }),
{
    let j = led_of(run, units, m).0.who[c];
    let a0 = led_of(run, units, m).0.ls[j].acts;
    let l = ls[j];
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    crate::over_why::lemma_closing_end(h, cfg, run, units, ls, m, c);
    assert(a0.take(a0.len() as int) =~= a0);
    crate::shut_silent::lemma_moves_from(h, cfg, run, units, ls, m, c, a0, a0.len() as int);
    assert(shut_from(h, cfg, l, a0, a0.len() as int));
    assert(said_from(h, cfg, l, whole(run, units, ls)[j], a0, a0.len() as int));
    reveal(said_moved);
}

/// What a view's reasons were they are at the next, of a connection closed for good.
#[verifier::spinoff_prover]
proof fn lemma_dry_kept_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, m).0.who.contains_key(c),
        ({
            let j = led_of(run, units, m).0.who[c];
            &&& dry_told(h, cfg, ls[j], led_of(run, units, m).0.ls[j].acts, run[m].hist.len() as int)
            &&& dry_told_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, m).0.ls[j].acts, run[m].hist.len() as int)
        }),
    ensures
        led_of(run, units, m + 1).0.who.contains_key(c),
        ({
            let j = led_of(run, units, m + 1).0.who[c];
            &&& dry_told(h, cfg, ls[j], led_of(run, units, m + 1).0.ls[j].acts, run[m + 1].hist.len() as int)
            &&& dry_told_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, m + 1).0.ls[j].acts, run[m + 1].hist.len() as int)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_shut_on(h, cfg, run, units, ls, m, c);
    let j = led_of(run, units, m).0.who[c];
    let a0 = led_of(run, units, m).0.ls[j].acts;
    let a = led_of(run, units, m + 1).0.ls[j].acts;
    crate::named::lemma_later(h, cfg, run, units, m, m + 1);
    lemma_dry_on(h, cfg, ls[j], whole(run, units, ls)[j], a0, a, run[m].hist.len() as int, run[m + 1].hist.len() as int);
}

/// The first view has no connection.
proof fn lemma_led_later(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i,
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        0 < i,
{
    if i == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    }
}

/// What holds of a slot closed for good holds the view before, where it was too.
#[verifier::spinoff_prover]
proof fn lemma_view_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 < i <= units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(run[i].slots[c].q.h3s.conn),
        !held_since(run, units, i, c),
        !timed_since(run, units, i, c),
        unretired(run, c, i),
    ensures
        run[i - 1].slots.contains_key(c),
        stays(run, c, i - 1, i),
        unretired(run, c, i - 1),
        !held_since(run, units, i - 1, c) && !timed_since(run, units, i - 1, c),
        !retire_end(run[i - 1].slots[c].q.h3s.conn),
{
    let m = i - 1;
    assert(run[m].slots.contains_key(c)) by {
        lemma_dry_there(h, cfg, run, units, m, c);
    }
    assert(stays(run, c, m, i));
    assert(unretired(run, c, m)) by {
        lemma_unretired_before(run, c, m, i);
    }
    assert(!held_since(run, units, m, c) && !timed_since(run, units, m, c)) by {
        lemma_since_next(run, units, m, c);
    }
    assert(!retire_end(run[m].slots[c].q.h3s.conn)) by {
        lemma_unretired_at(run, c, m, i);
    }
}

/// With no reason its logs show, it had no number left, and was there the view before.
#[verifier::spinoff_prover]
proof fn lemma_dry_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !held_since(run, units, i, c),
        !timed_since(run, units, i, c),
        unretired(run, c, i),
        !closed_sent(run[i].slots[c].q.h3s.conn),
        !peer_end(run[i].slots[c].q.h3s.conn),
        !tok_since(run, units, i, c),
        !retire_end(run[i].slots[c].q.h3s.conn),
    ensures
        0 < i,
        run[i - 1].slots.contains_key(c),
        stays(run, c, i - 1, i),
        unretired(run, c, i - 1),
        numbers_out(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
        !held_since(run, units, i - 1, c) && !timed_since(run, units, i - 1, c),
        !retire_end(run[i - 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(run_ok);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_dry_out(h, cfg, run, units, ls, i, c);
    lemma_led_later(run, units, i, c);
    lemma_view_before(h, cfg, run, units, i, c);
}

/// What its logs say of it; or, with no reason they show, that it had no number left and was there the view before.
#[verifier::spinoff_prover]
proof fn lemma_dry_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId) -> (logged: bool)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !held_since(run, units, i, c),
        !timed_since(run, units, i, c),
        unretired(run, c, i),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        logged ==> ({
            let j = led_of(run, units, i).0.who[c];
            &&& dry_told(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            &&& dry_told_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
        }),
        !logged ==> ({
            &&& 0 < i
            &&& run[i - 1].slots.contains_key(c)
            &&& stays(run, c, i - 1, i)
            &&& unretired(run, c, i - 1)
            &&& numbers_out(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts)
            &&& !closed_sent(run[i].slots[c].q.h3s.conn)
            &&& !held_since(run, units, i - 1, c) && !timed_since(run, units, i - 1, c)
            &&& !retire_end(run[i - 1].slots[c].q.h3s.conn) && !retire_end(run[i].slots[c].q.h3s.conn)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(stays(run, c, i, i));
    lemma_who_back(h, cfg, run, units, i, i, c);
    let q = run[i].slots[c].q.h3s.conn;
    lemma_view_logs(h, cfg, run, units, ls, i, c);
    lemma_unretired_at(run, c, i, i);
    if closed_sent(q) || peer_end(q) || tok_since(run, units, i, c) {
        return true;
    }
    lemma_dry_back(h, cfg, run, units, ls, i, c);
    false
}

/// Why slot `c` is closed for good at view `i`, its close not held back and its timer not fired: what its logs say, or numbers that
/// `master::spent` says are used up, or numbers that a close found used up which the acts show the reason of.
#[verifier::spinoff_prover]
proof fn lemma_dry(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !held_since(run, units, i, c),
        !timed_since(run, units, i, c),
        unretired(run, c, i),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& dry_told(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            &&& dry_told_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
        }),
    decreases i,
{
    if lemma_dry_before(h, cfg, run, units, ls, i, c) {
        return;
    }
    let m = i - 1;
    let p = run[m].slots[c].q.h3s.conn;
    if p.v_phase_spec() is Closed {
        lemma_dry(h, cfg, run, units, ls, m, c);
        lemma_dry_kept_on(h, cfg, run, units, ls, m, c);
    } else {
        lemma_dry_last(h, cfg, run, units, ls, m, c);
    }
}

/// ... of a connection that was not over the view before.
#[verifier::spinoff_prover]
proof fn lemma_dry_last(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Closed),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !closed_sent(run[m + 1].slots[c].q.h3s.conn),
        !retire_end(run[m].slots[c].q.h3s.conn),
        !retire_end(run[m + 1].slots[c].q.h3s.conn),
        !timed_since(run, units, m + 1, c),
        numbers_out(h, led_of(run, units, m + 1).0.ls[led_of(run, units, m + 1).0.who[c]].acts),
    ensures
        led_of(run, units, m + 1).0.who.contains_key(c),
        ({
            let j = led_of(run, units, m + 1).0.who[c];
            &&& dry_told(h, cfg, ls[j], led_of(run, units, m + 1).0.ls[j].acts, run[m + 1].hist.len() as int)
            &&& dry_told_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, m + 1).0.ls[j].acts, run[m + 1].hist.len() as int)
        }),
{
    let p = run[m].slots[c].q.h3s.conn;
    if p.v_phase_spec() is Open {
        assert(!times_out(run[m], units[m], run[m + 1], c)) by {
            assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
                reveal(run_told);
            }
            lemma_views(h, cfg, run, units);
            lemma_since_next(run, units, m, c);
        }
        lemma_dry_open(h, cfg, run, units, ls, m, c);
    } else {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(p);
        lemma_dry_shut(h, cfg, run, units, ls, m, c);
    }
}

proof fn lemma_unretired_at(run: Seq<SpecServer>, c: ConnId, m: int, i: int)
    requires
        unretired(run, c, i),
        0 <= m <= i,
        stays(run, c, m, i),
    ensures
        !retire_end(run[m].slots[c].q.h3s.conn),
{
    reveal(unretired);
}

proof fn lemma_unretired_before(run: Seq<SpecServer>, c: ConnId, m: int, i: int)
    requires
        unretired(run, c, i),
        0 <= m <= i,
        stays(run, c, m, i),
    ensures
        unretired(run, c, m),
{
    reveal(unretired);
    assert forall|k: int| 0 <= k <= m && #[trigger] stays(run, c, k, m) implies !retire_end(run[k].slots[c].q.h3s.conn) by {
        assert(stays(run, c, k, i));
    }
}

/// `gone_told::lemma_gone_how_said`, its numbers told as `master::spent` tells them.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_how_dry(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
        unretired(run, c, i),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            ||| gone_else_dry(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
                && else_dry_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            ||| spent(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
            ||| moved_about(h, ls[j])
            ||| failed_shut(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
            ||| exists|m: int| #[trigger] timed_slot(run, units, m, i, c)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let (s, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    let (a, q) = (w.ls[j].acts, s.slots[c].q.h3s.conn);
    let at = s.hist.len() as int;
    let l = ls[j];
    lemma_view_logs(h, cfg, run, units, ls, i, c);
    assert(stays(run, c, i, i));
    lemma_unretired_at(run, c, i, i);
    if closed_sent(q) || peer_end(q) || tok_since(run, units, i, c) {
        return;
    }
    let x = since(run, units, i, c);
    if x.held {
        let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] holds_back(run[m], units[m], c);
        lemma_held_told(h, cfg, run, units, ls, m, i, c);
        crate::over_why::lemma_held_said(h, cfg, run, units, ls, m, i, c);
        reveal(held_told);
    } else if x.timed {
        let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
        if !timed_slot(run, units, m, i, c) {
            lemma_how_timed(h, cfg, run, units, ls, m, i, c);
        }
    } else {
        lemma_dry(h, cfg, run, units, ls, i, c);
    }
}

/// `lemma_gone_how_dry` of a life never found holding its close back: no case is left to its client's having moved.
#[verifier::spinoff_prover]
pub proof fn lemma_how_unheld(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
        unretired(run, c, i),
        crate::gone_paths::never_held(run, units, led_of(run, units, i).0.who[c]),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            ||| gone_else_dry(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            ||| spent(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
            ||| failed_shut(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
            ||| exists|m: int| #[trigger] timed_slot(run, units, m, i, c)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let (s, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    let (a, q) = (w.ls[j].acts, s.slots[c].q.h3s.conn);
    let at = s.hist.len() as int;
    let l = ls[j];
    lemma_view_logs(h, cfg, run, units, ls, i, c);
    assert(stays(run, c, i, i));
    lemma_unretired_at(run, c, i, i);
    if closed_sent(q) || peer_end(q) || tok_since(run, units, i, c) {
        return;
    }
    let x = since(run, units, i, c);
    if x.held {
        let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] holds_back(run[m], units[m], c);
        lemma_who_back(h, cfg, run, units, m, i, c);
        assert(false) by {
            reveal(crate::gone_paths::never_held);
        }
    } else if x.timed {
        let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
        if !timed_slot(run, units, m, i, c) {
            lemma_how_timed(h, cfg, run, units, ls, m, i, c);
        }
    } else {
        lemma_dry(h, cfg, run, units, ls, i, c);
    }
}

/// Its timer's part of that: a slot whose timer fired at view `m`, long enough ago.
#[verifier::spinoff_prover]
proof fn lemma_how_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < i < units.len(),
        stays(run, c, m, i),
        times_out(run[m], units[m], run[m + 1], c),
        !timed_slot(run, units, m, i, c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c),
        unretired(run, c, i),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            ||| gone_else_dry(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
                && else_dry_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            ||| failed_shut(h, cfg, ls[j], led_of(run, units, i).0.ls[j].acts)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_views(h, cfg, run, units);
    lemma_who_back(h, cfg, run, units, m, i, c);
    let j = led_of(run, units, i).0.who[c];
    let a = led_of(run, units, i).0.ls[j].acts;
    let a0 = led_of(run, units, m).0.ls[j].acts;
    let at = run[i].hist.len() as int;
    let l = ls[j];
    let p = run[m].slots[c].q.h3s.conn;
    assert(run[m].slots.contains_key(c));
    assert(stays(run, c, m, i));
    lemma_unretired_at(run, c, m, i);
    if p.v_phase_spec() is Open {
        lemma_asked_told(h, cfg, run, units, ls, m, i, c);
    } else {
        lemma_ever_told(h, cfg, run, units, ls, m, i, c);
        lemma_timer_after(h, cfg, run, units, m, i, c);
        crate::over_why::lemma_state(h, cfg, run, units, ls, m, c);
        if p.v_phase_spec() is Closing && !closed_sent(p) {
            crate::over_why::lemma_closing_end(h, cfg, run, units, ls, m, c);
            assert(a.take(a0.len() as int) =~= a0);
            assert(end_shown(h, cfg, l, a, a0.len() as int));
            reveal(failed_shut);
        } else {
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(p);
            assert(!(p.v_phase_spec() is Closed));
            assert(p.v_phase_spec() is Draining || closed_sent(p));
            lemma_view_logs(h, cfg, run, units, ls, m, c);
            let at0 = run[m].hist.len() as int;
            assert(told_end(h, a0, at0));
            crate::named::lemma_later(h, cfg, run, units, m, i);
            lemma_told_after(h, a0, a, at0, at);
        }
    }
}

/// A connection that did nothing more has the same reasons.
proof fn lemma_told_after(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int, at2: int)
    requires
        a.is_prefix_of(b),
        !works_on(b, a.len() as int),
        at <= at2,
        told_end(h, a, at),
    ensures
        told_end(h, b, at2),
{
    lemma_in_quiet(h, a, b);
    lemma_kept_on(h, a, b);
    lemma_token_later(h, a, b, at, at2);
}

/// Of those, a close of ours and a reset stay as acts are added that open nothing.
pub(crate) proof fn lemma_kept_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        !works_on(b, a.len() as int),
    ensures
        closed_by_us(h, a) is Some ==> closed_by_us(h, b) is Some,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(a.is_prefix_of(q)) by {
            assert(a =~= q.take(a.len() as int));
        }
        assert(!works_on(q, a.len() as int)) by {
            if works_on(q, a.len() as int) {
                let n = choose|n: int| a.len() <= n < q.len() && #[trigger] live_act(q[n]);
                assert(q[n] == b[n]);
                assert(live_act(b[n]));
            }
        }
        lemma_kept_on(h, a, q);
        assert(!live_act(b[b.len() - 1]));
    }
}

// =====================================================================================================================
// Of the whole life with loss recovery's acts
// =====================================================================================================================

/// The reasons are those of the acts but loss recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_rest_dry(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        gone_else_dry(h, cfg, l, a, at),
        else_dry_moved(h, cfg, l, m, a, at),
        b.is_prefix_of(m.acts),
        l.acts.len() > 0,
    ensures
        gone_else_dry(h, cfg, m, b, at),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert(pkts(h, a) == pkts(h, b));
    lemma_token_blind(h, a, b, at);
    if told_why(h, a, at) {
        lemma_blind_closed(h, a);
        lemma_blind_closed(h, b);
        if asked_path(h, a) {
            lemma_asked_blind(h, a, b);
        }
    } else {
        lemma_rest_shut(h, cfg, l, m, a, b, at);
    }
}

/// What `master::spent` says of a connection no longer open it says at each later view of its slot.
#[verifier::spinoff_prover]
pub proof fn lemma_spent_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i <= k <= units.len(),
        run[i].slots.contains_key(c),
        stays(run, c, i, k),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c),
        spent(h, cfg, ls[led_of(run, units, i).0.who[c]], led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
    ensures
        run[k].slots.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == led_of(run, units, i).0.who[c],
        spent(h, cfg, ls[led_of(run, units, k).0.who[c]], led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
    decreases k - i,
{
    if i < k {
        let m = k - 1;
        assert(stays(run, c, i, m)) by {
            assert forall|n: int| i <= n <= m implies (#[trigger] run[n]).slots.contains_key(c) by {}
        }
        lemma_spent_later(h, cfg, run, units, ls, i, m, c);
        assert(run[k].slots.contains_key(c));
        assert(run_ok(h, cfg, run, units)) by {
            reveal(run_told);
            reveal(server_ok_run);
        }
        lemma_run_at(h, cfg, run, units, m);
        crate::drain_told::lemma_unit_as(run[m], units[m], run[k], c);
        lemma_shut_on(h, cfg, run, units, ls, m, c);
        let j = led_of(run, units, m).0.who[c];
        lemma_dry_on(h, cfg, ls[j], ls[j], led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts, 0, 0);
    }
}

/// `lemma_rest_dry` of a connection whose close nothing told (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_rest_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        gone_else_dry(h, cfg, l, a, at),
        else_dry_moved(h, cfg, l, m, a, at),
        b.is_prefix_of(m.acts),
        l.acts.len() > 0,
        !told_why(h, a, at),
        pkts(h, a) == pkts(h, b),
    ensures
        gone_else_dry(h, cfg, m, b, at),
{
    if unproved(a) {
        lemma_unproved_blind(a, b);
    }
    lemma_said_carried(h, cfg, l, m, a, b);
}

/// A reason that `m` has too, shown of the acts `b` of `m` (split off for the rlimit).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_said_carried(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        b.is_prefix_of(m.acts),
        l.acts.len() > 0,
        said_moved(h, cfg, l, m, a),
    ensures
        shut_said(h, cfg, m, b),
{
    reveal(said_moved);
    let n = choose|n: int| #[trigger] said_from(h, cfg, l, m, a, n);
    let k = crate::moved_over::lemma_reason_carried(h, cfg, l, m, a, b, n);
    assert(shut_from(h, cfg, m, b, k));
}

/// And so is `master::spent`.
#[verifier::spinoff_prover]
pub proof fn lemma_rest_is_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        spent(h, cfg, l, a),
    ensures
        spent(h, cfg, m, b),
{
    hide(discarded);
    assert(alike(m, l, b, a));
    lemma_folds(h, cfg, l, m, a, b);
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert(pkts(h, a) == pkts(h, b));
    assert forall|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) implies !space_done(h, cfg, m, b, k) by {
        if discarded(h, cfg, m, b, k) {
            lemma_discarded(h, cfg, m, l, b, a, k);
        }
    }
    crate::blind::lemma_blind_sealing(h, a, PacketKind::Initial, 0);
    crate::blind::lemma_blind_sealing(h, b, PacketKind::Initial, 0);
    crate::blind::lemma_blind_sealing(h, a, PacketKind::Handshake, 0);
    crate::blind::lemma_blind_sealing(h, b, PacketKind::Handshake, 0);
    if exists|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k) {
        let k = choose|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k);
        assert(sent_since_ack(h, b, k) == sent_since_ack(h, a, k));
        assert(!space_done(h, cfg, m, b, k) && untold(h, b, k));
    }
}

/// Apart, its quantifier's witness being costly beside a run's facts.
proof fn lemma_stays_self(run: Seq<SpecServer>, c: ConnId, i: int)
    requires
        run[i].slots.contains_key(c),
    ensures
        stays(run, c, i, i),
{
}

proof fn lemma_stays_two(run: Seq<SpecServer>, c: ConnId, m: int)
    requires
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
    ensures
        stays(run, c, m, m + 1),
{
}

/// A slot closed at view `i` with no IDs to retire was there the view before.
#[verifier::spinoff_prover]
proof fn lemma_dry_prior(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(run[i].slots[c].q.h3s.conn),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        i > 0,
        run[i - 1].slots.contains_key(c),
{
    assert(i > 0) by {
        if i == 0 {
            assert(led_of(run, units, 0).0.ls.len() == 0);
        }
    }
    lemma_views(h, cfg, run, units);
    lemma_dry_there(h, cfg, run, units, i - 1, c);
}

/// What the logs of view `i` say of why slot `c` is closed, and that no packet of it had us retire IDs.
#[verifier::spinoff_prover]
proof fn lemma_dry_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        unretired(run, c, i),
    ensures
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        !retire_end(run[i].slots[c].q.h3s.conn),
        led_of(run, units, i).0.who.contains_key(c),
        (closed_sent(run[i].slots[c].q.h3s.conn) || peer_end(run[i].slots[c].q.h3s.conn) || tok_since(run, units, i, c))
            ==> told_end(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, run[i].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(told_end);
    lemma_stays_self(run, c, i);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_unretired_at(run, c, i, i);
    lemma_view_logs(h, cfg, run, units, ls, i, c);
}

/// The connection of slot `c` is closing at view `m`.
pub open spec fn closing_at(run: Seq<SpecServer>, c: ConnId, m: int) -> bool {
    run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing
}

/// The logs of view `i`, or `master::spent`, say why slot `c` is closed.
#[verifier::opaque]
pub open spec fn logs_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId) -> bool {
    let w = led_of(run, units, i).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    told_end(h, a, run[i].hist.len() as int) || spent(h, cfg, l, a)
}

/// Why slot `c` is closed for good at view `i`, no timer of its own having run out and no packet having had us retire IDs: its logs say so, or
/// `master::spent` does, or it was closing before, with all that says of it.
#[verifier::opaque]
pub open spec fn closed_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId) -> bool {
    ||| logs_why(h, cfg, run, units, ls, i, c)
    ||| exists|m: int| 0 <= m <= i && stays(run, c, m, i) && #[trigger] closing_at(run, c, m)
}

/// So it is, at every such view.
#[verifier::spinoff_prover]
pub proof fn lemma_count_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !timed_since(run, units, i, c),
        unretired(run, c, i),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        closed_why(h, cfg, run, units, ls, i, c),
    decreases i,
{
    lemma_dry_facts(h, cfg, run, units, ls, i, c);
    let q = run[i].slots[c].q.h3s.conn;
    if closed_sent(q) || peer_end(q) || tok_since(run, units, i, c) {
        assert(closed_why(h, cfg, run, units, ls, i, c)) by {
            reveal(closed_why);
            reveal(logs_why);
        }
        return;
    }
    lemma_dry_prior(h, cfg, run, units, i, c);
    let m = i - 1;
    assert(m + 1 == i);
    lemma_stays_two(run, c, m);
    lemma_unretired_at(run, c, m, i);
    let p = run[m].slots[c].q.h3s.conn;
    if p.v_phase_spec() is Closed {
        lemma_unretired_before(run, c, m, i);
        lemma_since_next(run, units, m, c);
        lemma_count_why(h, cfg, run, units, ls, m, c);
        lemma_count_on(h, cfg, run, units, ls, m, c);
        reveal(closed_why);
        if exists|n: int| 0 <= n <= m && stays(run, c, n, m) && #[trigger] closing_at(run, c, n) {
            let n = choose|n: int| 0 <= n <= m && stays(run, c, n, m) && #[trigger] closing_at(run, c, n);
            assert(stays(run, c, n, i)) by {
                assert forall|y: int| n <= y <= i implies (#[trigger] run[y]).slots.contains_key(c) by {
                    if y <= m {
                        assert(stays(run, c, n, m));
                    }
                }
            }
        }
    } else if p.v_phase_spec() is Closing {
        assert(closed_why(h, cfg, run, units, ls, i, c)) by {
            reveal(closed_why);
            reveal(closing_at);
            assert(stays(run, c, m, i) && closing_at(run, c, m));
        }
    } else if p.v_phase_spec() is Draining {
        lemma_count_drained(h, cfg, run, units, ls, m, c);
    } else {
        assert(!times_out(run[m], units[m], run[i], c)) by {
            lemma_views(h, cfg, run, units);
            lemma_since_next(run, units, m, c);
        }
        lemma_dry_open(h, cfg, run, units, ls, m, c);
        assert(closed_why(h, cfg, run, units, ls, i, c)) by {
            reveal(closed_why);
            reveal(logs_why);
        }
    }
}

/// What the logs said of a connection closed for good they say a view later.
#[verifier::spinoff_prover]
proof fn lemma_count_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closed,
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c),
        logs_why(h, cfg, run, units, ls, m, c) ==> logs_why(h, cfg, run, units, ls, m + 1, c),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_shut_on(h, cfg, run, units, ls, m, c);
    let j = led_of(run, units, m).0.who[c];
    lemma_run_at(h, cfg, run, units, m);
    crate::taken::lemma_unit_adds(run[m], units[m], run[m + 1]);
    lemma_dry_on(h, cfg, ls[j], ls[j], led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts, run[m].hist.len() as int, run[m + 1].hist.len() as int);
    reveal(logs_why);
}

/// One that was draining the view before: its logs said why then, and say so still.
#[verifier::spinoff_prover]
proof fn lemma_count_drained(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !retire_end(run[m].slots[c].q.h3s.conn),
    ensures
        closed_why(h, cfg, run, units, ls, m + 1, c),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_shut_on(h, cfg, run, units, ls, m, c);
    let j = led_of(run, units, m).0.who[c];
    lemma_view_logs(h, cfg, run, units, ls, m, c);
    crate::over_why::lemma_state(h, cfg, run, units, ls, m, c);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    crate::over_why::lemma_hist_on(h, cfg, run, units, m, m + 1);
    lemma_dry_on(h, cfg, ls[j], ls[j], led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts, run[m].hist.len() as int, run[m + 1].hist.len() as int);
    reveal(closed_why);
    reveal(logs_why);
}

/// A run has one view more than units.
proof fn lemma_views(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
{
}

} // verus!
