//! `master::gone_ok` of a connection that ended for what TLS made of the client's bytes (a handshake that failed): it is kept for three
//! PTOs from then on (RFC 9000 §10.2). Such an end has no packet for its ground: the call that ran TLS may have taken packets after it, and
//! often it is the first datagram of all. What it needs is said of the acts (`closed_by_tls`): no packet of the datagram of the last one
//! opened had an ACK, a PATH_RESPONSE or a frame that has us retire connection IDs, so the round trip is the one the datagrams before it
//! left (RFC 9002 §5.3); or that packet was the only one of its datagram, not 1-RTT and not of the first, so the round trip is read off it
//! (`gone_lone::lone_last`, proved in `gone_tls_lone`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::amps::no_drop;
use crate::gone::*;
use crate::gone_paths::{never_held, open_one, rtts_at, rtts_told};
use crate::gone_told::lemma_gone_unit;
use quic::api_spec::evict::path_slot;
use crate::gone_kept::*;
use crate::gone_kept::heard_at;
use crate::gone_told::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_tied::held_in;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::{rtt_base, rtt_init};
use tls::config::SpecCertChain;
use quic::api_spec::conn_vocab::unfold::*;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quic::api_spec::numbered::spent_count;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::api_spec::qs_acts::got_pkts;
use crate::slept::lemma_went_on;
use crate::h3_told::is_said;
use crate::gone_first::{lemma_from_home, lemma_unit_rec};
use crate::gone_lone::lone_before;
use crate::gone_tls_lone::{lemma_log_plain, lemma_lone_call};
use quic::api_spec::conn_api::SpecPathRtt;
use quictls::api_spec::qs_view::SpecRand;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use tls::flight::SpecTlsEvent;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The frames of such a packet: no ACK, no PATH_RESPONSE, and no NEW_CONNECTION_ID that retires.
pub open spec fn mild_frames(fs: Seq<SpecFrame>) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is Ack) && !(fs[j] is PathResponse) && !quic::conn::retires(fs[j])
}

pub open spec fn mild(x: Act) -> bool {
    x matches Act::Opened { p, .. } ==> mild_frames(p.frames)
}

pub open spec fn mild_acts(a: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < a.len() ==> mild(#[trigger] a[v])
}

/// We sent a datagram, `a[n - 1]`, and then opened a packet, `a[j]`, and what TLS had read of the client's max_ack_delay by `n` it kept
/// to `e`: the parameters were there before the datagram that TLS failed on.
#[verifier::opaque]
pub open spec fn read_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    exists|n: int, j: int| #![trigger a[n - 1], a[j]]
        0 < n <= j < e && j < a.len() && a[n - 1] is Sent && a[j] is Opened
            && forall|k: int| n <= k <= e ==> their_mad(#[trigger] tls(h, cfg, l, a.take(k)).1) == their_mad(tls(h, cfg, l, a.take(e)).1)
}

/// TLS failed within the first `e` of the acts `a`, nothing having ended the connection before; and the client's max_ack_delay, as far as
/// TLS had read it then, is at most the default, or it was read before the last datagram.
pub open spec fn tls_failed_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    &&& 0 < e <= a.len() && tls(h, cfg, l, a.take(e)).2 is Some
    &&& forall|i: int| 0 <= i < e ==> !ending(h, cfg, l, #[trigger] a.take(i))
    &&& their_mad(tls(h, cfg, l, a.take(e)).1) <= 25_000 || read_before(h, cfg, l, a, e)
}

/// The datagram `h[at]` an opened packet came in.
pub open spec fn dgram(h: Seq<Ev>, x: Act) -> Seq<u8> {
    ev_data(h[x->Opened_at])
}

/// The last packet opened, `a[j]`, was before TLS failed at `e`, and no packet of a datagram with its bytes had such a frame.
#[verifier::opaque]
pub open spec fn mild_last(h: Seq<Ev>, a: Seq<Act>, e: int) -> bool {
    exists|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| j < i < a.len() ==> !((#[trigger] a[i]) is Opened))
        && (forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened && dgram(h, a[i]) == dgram(h, a[j]) ==> mild(a[i]))
}

/// The packets of the call that failed leave the round trip readable.
pub open spec fn quiet_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int) -> bool {
    mild_acts(a) || mild_last(h, a, e) || crate::gone_lone::lone_last(h, cfg, l, a, e)
}

/// A handshake that failed ended the connection, and no other ground of a drop is there.
pub open spec fn closed_by_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    &&& exists|e: int| #[trigger] tls_failed_at(h, cfg, l, a, e) && quiet_end(h, cfg, l, a, e)
    &&& !was_reset(a) && !asked_ever(h, a)
}

/// Wherever TLS failed: the server had, before that unit, a path to where the acts have the connection then (`lemma_moved_there` needs no
/// more), or no packet moved an estimate (`mild_acts`: every address has the initial round trip, so any path of the slot serves), or its
/// probe timeout after the unit is no shorter than that address's round trip gives. Only the last case is left to prove: a path the failing
/// datagram's own packet added, after a packet that moved an estimate.
#[verifier::opaque]
pub open spec fn tls_new_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|m: int, c: ConnId, e: int| 0 <= m < units.len() && #[trigger] open_one(run, units, m, c) && !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
        && #[trigger] tls_failed_at(h, cfg, ls[led_of(run, units, m).0.who[c]], ls[led_of(run, units, m).0.who[c]].acts.drop_last(), e) ==> ({
        let j = led_of(run, units, m).0.who[c];
        let f = whole_of(run, units, m + 1)[j];
        let x = current_path(h, cfg, ls[j], f.take(e));
        run[m].slots[c].addrs.contains_value(x) || mild_acts(ls[j].acts.drop_last()) || run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], f.take(e), x),
            their_mad(tls(h, cfg, ls[j], f).1), PacketKind::OneRtt)
    })
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// `f` are acts of the life whose are `a`, but for a `Gone` at its end.
#[verifier::opaque]
pub open spec fn agree(f: Seq<Act>, a: Seq<Act>) -> bool {
    &&& forall|v: int| 0 <= v < f.len() && v < a.len() ==> a[v] == #[trigger] f[v]
    &&& forall|v: int| 0 <= v < f.len() && (#[trigger] f[v]) is Opened ==> v < a.len()
}

/// The acts from `n` on had no such frame.
pub open spec fn mild_from(a: Seq<Act>, n: int) -> bool {
    forall|v: int| n <= v < a.len() ==> mild(#[trigger] a[v])
}

/// Two estimates of the round trip with one value.
pub open spec fn same_est(x: SpecPathRtt, y: SpecPathRtt) -> bool {
    x.smoothed == y.smoothed && x.var == y.var
}

/// With no ACK the round trip stays.
pub(crate) proof fn lemma_mild_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n <= a.len(),
        mild_from(a, n),
        homebody(h, a, x),
    ensures
        same_est(rtt(h, cfg, l, a, x), rtt(h, cfg, l, a.take(n), x)),
    decreases a.len(),
{
    if a.len() > n {
        let q = a.drop_last();
        assert(mild_from(q, n)) by {
            assert forall|v: int| n <= v < q.len() implies mild(#[trigger] q[v]) by {
                assert(q[v] == a[v]);
            }
        }
        assert(a =~= q.push(a.last()));
        lemma_home_push(h, q, a.last(), x);
        lemma_mild_rtt(h, cfg, l, q, n, x);
        assert(q.take(n) =~= a.take(n));
        assert(mild(a[a.len() - 1]));
        if a.last() is Opened {
            lemma_mild_acked(h, cfg, l, q, a.last(), a.last()->Opened_p.frames.len() as int, x);
        }
    } else {
        assert(a.take(n) =~= a);
    }
}

pub(crate) proof fn lemma_mild_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Addr)
    requires
        o is Opened && mild(o),
        0 <= n <= o->Opened_p.frames.len(),
        homebody(h, q, x),
        home_act(h, o, x),
    ensures
        same_est(rtt_acked(h, cfg, l, q, o, n, x), rtt(h, cfg, l, q, x)),
    decreases n,
{
    let p = o->Opened_p;
    let z = cut_to(o, n);
    assert(home_act(h, z, x)) by {
        assert(z->Opened_p.frames == p.frames.take(n));
        assert(no_reply(p.frames.take(n))) by {
            assert forall|i: int| 0 <= i < p.frames.take(n).len() implies !((#[trigger] p.frames.take(n)[i]) is PathResponse) by {
                assert(p.frames.take(n)[i] == p.frames[i]);
            }
        }
    }
    lemma_home_push(h, q, z, x);
    crate::home::lemma_home_confirms(h, q.push(z), x, x);
    if 0 < n <= p.frames.len() {
        lemma_mild_acked(h, cfg, l, q, o, n - 1, x);
        assert(!(p.frames[n - 1] is Ack));
    }
}

/// Once TLS failed it reads no more.
/// With no ACK the round trip to every address stays, whatever addresses the client used.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_mild_any(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n <= a.len(),
        mild_from(a, n),
        forall|v: int| n <= v < a.len() ==> !(#[trigger] a[v] is Dropped),
    ensures
        same_est(rtt(h, cfg, l, a, x), rtt(h, cfg, l, a.take(n), x)),
    decreases a.len(),
{
    if a.len() > n {
        let q = a.drop_last();
        assert(mild_from(q, n)) by {
            assert forall|v: int| n <= v < q.len() implies mild(#[trigger] q[v]) by {
                assert(q[v] == a[v]);
            }
        }
        assert forall|v: int| n <= v < q.len() implies !(#[trigger] q[v] is Dropped) by {
            assert(q[v] == a[v]);
        }
        lemma_mild_any(h, cfg, l, q, n, x);
        assert(q.take(n) =~= a.take(n));
        assert(mild(a[a.len() - 1]) && !(a[a.len() - 1] is Dropped));
        if a.last() is Opened {
            lemma_mild_packet(h, cfg, l, q, a.last(), a.last()->Opened_p.frames.len() as int, x);
        }
    } else {
        assert(a.take(n) =~= a);
    }
}

/// A packet with no PATH_RESPONSE that is no Handshake packet confirms no address (RFC 9000 §8.2.3).
proof fn lemma_mild_unconfirmed(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, x: Addr)
    requires
        o is Opened && mild(o),
        0 <= n <= o->Opened_p.frames.len(),
    ensures
        !confirms(h, q.push(cut_to(o, n)), x),
{
    let z = cut_to(o, n);
    let b = q.push(z);
    assert(b.drop_last() =~= q);
    assert(z->Opened_p.frames =~= o->Opened_p.frames.take(n));
    if confirms(h, b, x) {
        assert(z->Opened_p.kind is OneRtt);
        let c = since_drop(h, q, x);
        let d = c.push(z);
        assert(since_drop(h, b, x) == d);
        if answered_in(h, d, x, false) {
            reveal(answered_in);
            let (i, y) = choose|i: int, y: Seq<u8>| #![trigger answered_by(d[i], y)] 0 <= i < d.len() && answered_by(d[i], y) && answer_counts(h, d.take(i), x, y, false);
            if i == c.len() {
                assert(d[i] == z);
                let k = choose|k: int| 0 <= k < z->Opened_p.frames.len() && z->Opened_p.frames[k] == SpecFrame::PathResponse(y);
                assert(z->Opened_p.frames[k] == o->Opened_p.frames[k]);
            } else {
                assert(d[i] == c[i]);
                assert(d.take(i) =~= c.take(i));
                assert(answered_by(c[i], y));
                assert(answered_in(h, c, x, false));
            }
        }
        if exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
            assert(q[i] == b[i]);
        }
    }
}

proof fn lemma_mild_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Addr)
    requires
        o is Opened && mild(o),
        0 <= n <= o->Opened_p.frames.len(),
    ensures
        same_est(rtt_acked(h, cfg, l, q, o, n, x), rtt(h, cfg, l, q, x)),
    decreases n,
{
    lemma_mild_unconfirmed(h, q, o, n, x);
    if 0 < n {
        lemma_mild_packet(h, cfg, l, q, o, n - 1, x);
        assert(!(o->Opened_p.frames[n - 1] is Ack) && !(o->Opened_p.frames[n - 1] is PathResponse));
    }
}

proof fn lemma_stopped(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int)
    requires
        0 <= e <= a.len(),
        tls(h, cfg, l, a.take(e)).2 is Some,
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, l, a.take(e)),
    decreases a.len(),
{
    if e < a.len() {
        let b = a.drop_last();
        assert(b.take(e) =~= a.take(e));
        lemma_stopped(h, cfg, l, b, e);
    } else {
        assert(a.take(e) =~= a);
    }
}

pub(crate) proof fn lemma_failed_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        tls(h, cfg, l, a).2 is Some,
    ensures
        ending(h, cfg, l, a),
{
    assert(must_end(h, cfg, l, a));
}

/// `end_at` tells of the first acts after which the connection was ending.
pub(crate) proof fn lemma_end_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        0 < m <= a.len(),
        ending(h, cfg, l, a.take(m)),
        forall|i: int| 0 <= i < m ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a.take(m)) + ended_for(h, cfg, l, a.take(m), false)),
    decreases a.len(),
{
    let b = a.drop_last();
    if a.len() == m {
        assert(a.take(m) =~= a);
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_not_ended(h, cfg, l, b);
    } else {
        assert(b.take(m) =~= a.take(m));
        assert forall|i: int| 0 <= i < m implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_end_first(h, cfg, l, b, m);
    }
}

pub(crate) proof fn lemma_not_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, false) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_not_ended(h, cfg, l, b);
        assert(a.take(a.len() as int) =~= a);
    }
}

pub(crate) proof fn lemma_upto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        kept_upto(h, cfg, l, a, n, false) <= kept_for(h, cfg, l, a, false),
    decreases n,
{
    if n > 0 {
        lemma_upto_low(h, cfg, l, a, (n - 1) as nat);
    }
}

/// The period from the end that TLS made is over once three times `pto` have passed since a time no earlier than it, and `pto` is no
/// shorter than the round trip the acts until then give.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tls_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, x: Addr, t0: int, pto: int)
    requires
        tls_failed_at(h, cfg, l, a, e),
        // where the connection was when TLS failed
        current_path(h, cfg, l, a.take(e)) == x,
        time_of(h, a.take(e)) <= t0,
        pto >= rtt_base(rtt(h, cfg, l, a.take(e), x), their_mad(tls(h, cfg, l, a.take(e)).1), PacketKind::OneRtt),
        t0 + 3 * pto <= time_of(h, a),
    ensures
        gone_ok(h, cfg, l, a),
{
    let b = a.take(e);
    lemma_failed_ends(h, cfg, l, b);
    crate::gone_waited::lemma_three(h, cfg, l, b, x);
    assert(kept_for(h, cfg, l, b, false) <= 3 * pto);
    crate::closing_period::lemma_closed_bound(h, cfg, l, b, false);
    assert(ended_for(h, cfg, l, b, false) <= kept_for(h, cfg, l, b, false)) by {
        if b.last() is Opened {
            lemma_upto_low(h, cfg, l, b, b.last()->Opened_p.frames.len());
        }
    }
    lemma_end_first(h, cfg, l, a, e);
}

/// `Gone` is mild too.
pub(crate) proof fn lemma_mild_gone(a: Seq<Act>)
    requires
        a.len() > 0 && a.last() is Gone,
        mild_acts(a.drop_last()),
    ensures
        mild_acts(a),
{
    assert forall|v: int| 0 <= v < a.len() implies mild(#[trigger] a[v]) by {
        if v < a.len() - 1 {
            assert(a.drop_last()[v] == a[v]);
        }
    }
}

// =====================================================================================================================
// Acts and logs
// =====================================================================================================================

pub(crate) proof fn lemma_mild_strip(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        mild_acts(a),
    ensures
        mild_acts(b),
{
    assert forall|v: int| 0 <= v < b.len() implies mild(#[trigger] b[v]) by {
        if b[v] is Opened {
            let n = lemma_place(a, b, v);
            assert(mild(a[n]));
            assert(blank(a[n]) == blank(b[v]));
        }
    }
}

/// No packet that the log says was taken had such a frame.
pub(crate) open spec fn mild_log(x: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames))
}

pub(crate) proof fn lemma_mild_norm(x: Seq<TlsCall>)
    ensures
        mild_log(norm(x)) <==> mild_log(x),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        lemma_mild_norm(y);
        assert(x =~= y.push(x.last()));
        lemma_mild_push(y, x.last());
        if kept(x.last()) {
            lemma_mild_push(norm(y), plain(x.last(), seen_in(y, x.last())));
        }
    }
}

pub(crate) proof fn lemma_mild_push(x: Seq<TlsCall>, e: TlsCall)
    ensures
        mild_log(x.push(e)) <==> mild_log(x) && (e matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)),
{
    let y = x.push(e);
    assert(y[x.len() as int] == e);
    if mild_log(y) {
        assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
            assert(y[i] == x[i]);
        }
    }
}

/// The last packet that the log says was taken is one of its entries.
pub(crate) proof fn lemma_mild_pkts(x: Seq<TlsCall>)
    requires
        mild_log(x),
    ensures
        forall|i: int| 0 <= i < quictls::api_spec::qs_acts::got_pkts(x).len() ==> mild_frames((#[trigger] quictls::api_spec::qs_acts::got_pkts(x)[i]).frames),
    decreases x.len(),
{
    if x.len() > 0 {
        let y = x.drop_last();
        assert(x =~= y.push(x.last()));
        lemma_mild_push(y, x.last());
        lemma_mild_pkts(y);
    }
}

/// A connection whose acts are such has such a log, and no packet had it retire anything.
pub(crate) proof fn lemma_mild_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        told_by(h, cfg.chains, l, q.log),
        mild_acts(l.acts),
        quictls::api_spec::qs_link::pkts_told(q),
    ensures
        quictls::qsg::born_rtt::quiet_log(q.log),
        q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(q.h3s.conn.rx_log.last()),
{
    let r = raw(h, l.acts);
    assert(mild_log(r)) by {
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
            assert(mild(l.acts[i]));
        }
    }
    lemma_mild_norm(r);
    lemma_mild_norm(q.log);
    assert(norm(r) == norm(q.log)) by {
        reveal(told_by);
    }
    assert forall|i: int| 0 <= i < q.log.len() implies (#[trigger] q.log[i] matches TlsCall::Got { p, .. } ==> quictls::qsg::born_rtt::rtt_quiet(p.frames)) by {
        if q.log[i] is Got {
            assert(mild_frames(q.log[i]->Got_p.frames));
        }
    }
    let c = q.h3s.conn;
    if c.rx_log.len() > 0 {
        lemma_mild_pkts(q.log);
        let n = c.rx_log.len() - 1;
        assert(quictls::api_spec::qs_link::rx_pkts(c) == quictls::api_spec::qs_acts::got_pkts(q.log)) by {
            reveal(quictls::api_spec::qs_link::pkts_told);
        }
        assert(quictls::api_spec::qs_link::rx_pkts(c)[n] == c.rx_log.last().p);
        assert(mild_frames(c.rx_log.last().p.frames));
    }
}

// =====================================================================================================================
// The packets of the call in which TLS failed
// =====================================================================================================================

pub(crate) proof fn lemma_strip_cat(a: Seq<Act>, b: Seq<Act>)
    ensures
        strip(a + b) == strip(a) + strip(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(strip(a) + strip(b) =~= strip(a));
    } else {
        lemma_strip_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(strip(a + b) =~= strip(a) + strip(b));
    }
}

/// An act that is none of recovery's is among those left.
pub(crate) proof fn lemma_strip_has(a: Seq<Act>, i: int) -> (v: int)
    requires
        0 <= i < a.len(),
        !is_rec(a[i]),
    ensures
        0 <= v < strip(a).len() && strip(a)[v] == blank(a[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if i == a.len() - 1 {
        strip(b).len() as int
    } else {
        assert(b[i] == a[i]);
        lemma_strip_has(b, i)
    }
}

pub(crate) proof fn lemma_strip_from(a: Seq<Act>, v: int) -> (i: int)
    requires
        0 <= v < strip(a).len(),
    ensures
        0 <= i < a.len() && !is_rec(a[i]) && strip(a)[v] == blank(a[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if !is_rec(a.last()) && v == strip(b).len() {
        a.len() - 1
    } else {
        let i = lemma_strip_from(b, v);
        assert(b[i] == a[i]);
        i
    }
}

/// The opened packets of a log's acts are of its datagram, and each packet it took is one of them.
pub(crate) proof fn lemma_log_opened(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n && k <= log.len(),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() && (#[trigger] log_acts(log, n, k, at, r, m)[v]) is Opened
            ==> log_acts(log, n, k, at, r, m)[v]->Opened_at == at,
        forall|i: int| n <= i < k && (#[trigger] log[i]) is Got ==> exists|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len()
            && (#[trigger] log_acts(log, n, k, at, r, m)[v]) is Opened && log_acts(log, n, k, at, r, m)[v]->Opened_p == log[i]->Got_p,
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_opened(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k, at, r, m);
        assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
        assert(!kept(log[k - 1]) ==> ys == xs);
        assert forall|i: int| n <= i < k && (#[trigger] log[i]) is Got implies exists|v: int| 0 <= v < ys.len() && (#[trigger] ys[v]) is Opened
            && ys[v]->Opened_p == log[i]->Got_p by {
            if i == k - 1 {
                assert(kept(log[i]));
                assert(ys[xs.len() as int] is Opened);
            } else {
                let v = choose|v: int| 0 <= v < xs.len() && (#[trigger] xs[v]) is Opened && xs[v]->Opened_p == log[i]->Got_p;
                assert(ys[v] == xs[v]);
            }
        }
        assert forall|v: int| 0 <= v < ys.len() && (#[trigger] ys[v]) is Opened implies ys[v]->Opened_at == at by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            }
        }
    }
}

/// With the acts `f1` of a unit that opened packets of `h[at]` alone after `f0`: those packets are mild, by the last one opened.
pub(crate) proof fn lemma_new_mild(h: Seq<Ev>, a: Seq<Act>, f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>,
    n: int, at: int, r: int, m: nat, e: int)
    requires
        f0.is_prefix_of(f1),
        strip(f0) == strip(w0),
        strip(f1) == strip(w1),
        0 <= n <= log.len(),
        w1 == w0 + (log_acts(log, n, log.len() as int, at, r, m) + ss),
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened),
        mild_acts(a) || mild_last(h, a, e),
        agree(f1, a),
        e <= f1.len(),
    ensures
        mild_from(f1, f0.len() as int),
        forall|i: int| n <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)),
{
    reveal(agree);
    reveal(mild_last);
    let k0 = f0.len() as int;
    let ys = log_acts(log, n, log.len() as int, at, r, m);
    let nw = ys + ss;
    let t = f1.skip(k0);
    assert(strip(t) == strip(nw)) by {
        assert(f1 =~= f0 + t);
        lemma_strip_cat(f0, t);
        lemma_strip_cat(w0, nw);
        assert(strip(t) =~= strip(f1).skip(strip(f0).len() as int));
        assert(strip(nw) =~= strip(w1).skip(strip(w0).len() as int));
    }
    lemma_log_opened(log, n, log.len() as int, at, r, m);
    assert forall|v: int| k0 <= v < f1.len() implies mild(#[trigger] f1[v]) by {
        if f1[v] is Opened {
            assert(a[v] == f1[v]);
            if !mild_acts(a) {
                assert(t[v - k0] == f1[v]);
                let u = lemma_strip_has(t, v - k0);
                let i2 = lemma_strip_from(nw, u);
                assert(nw[i2] is Opened && nw[i2]->Opened_at == f1[v]->Opened_at);
                assert(i2 < ys.len()) by {
                    if i2 >= ys.len() {
                        assert(nw[i2] == ss[i2 - ys.len()]);
                    }
                }
                assert(nw[i2] == ys[i2]);
                assert(f1[v]->Opened_at == at);
                let j = choose|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| j < i < a.len() ==> !((
                    #[trigger] a[i]) is Opened)) && (forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened && dgram(h, a[i]) == dgram(h, a[j])
                    ==> mild(a[i]));
                assert(v <= j) by {
                    if v > j {
                        assert(a[v] is Opened);
                    }
                }
                assert(f1[j] is Opened || !(f1[j] is Opened));
                assert(dgram(h, a[v]) == dgram(h, a[j])) by {
                    lemma_new_at(a, f1, k0, t, nw, ys, ss, at, j);
                }
            }
        }
    }
    assert forall|i: int| n <= i < log.len() implies (#[trigger] log[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
        if log[i] is Got {
            let i2 = choose|v: int| 0 <= v < ys.len() && (#[trigger] ys[v]) is Opened && ys[v]->Opened_p == log[i]->Got_p;
            assert(nw[i2] == ys[i2]);
            let u = lemma_strip_has(nw, i2);
            let i3 = lemma_strip_from(t, u);
            assert(t[i3] == f1[k0 + i3]);
            assert(mild(f1[k0 + i3]));
        }
    }
}

/// An opened act of `a` at `j`, at or after a new one, is new too: of the unit's datagram.
pub(crate) proof fn lemma_new_at(a: Seq<Act>, f1: Seq<Act>, k0: int, t: Seq<Act>, nw: Seq<Act>, ys: Seq<Act>, ss: Seq<Act>, at: int, j: int)
    requires
        0 <= k0 <= j < f1.len(),
        j < a.len() && a[j] == f1[j] && a[j] is Opened,
        t == f1.skip(k0),
        strip(t) == strip(nw),
        nw == ys + ss,
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened),
        forall|v: int| 0 <= v < ys.len() && (#[trigger] ys[v]) is Opened ==> ys[v]->Opened_at == at,
    ensures
        a[j]->Opened_at == at,
{
    assert(t[j - k0] == f1[j]);
    let u = lemma_strip_has(t, j - k0);
    let i2 = lemma_strip_from(nw, u);
    assert(nw[i2] is Opened && nw[i2]->Opened_at == f1[j]->Opened_at);
    assert(i2 < ys.len()) by {
        if i2 >= ys.len() {
            assert(nw[i2] == ss[i2 - ys.len()]);
        }
    }
    assert(nw[i2] == ys[i2]);
}

/// A first datagram's acts are of one datagram: no packet of it is the only one of its own.
pub(crate) proof fn lemma_born_not_lone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f1: Seq<Act>, w1: Seq<Act>, ss: Seq<Act>, log: Seq<TlsCall>, at: int, r: int, e: int)
    requires
        strip(f1) == strip(w1),
        1 <= log.len(),
        w1 == Seq::<Act>::empty() + (log_acts(log, 1, log.len() as int, at, r, 0) + ss),
        forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened),
        agree(f1, a),
        e <= f1.len(),
        crate::gone_lone::lone_last(h, cfg, l, a, e),
    ensures
        false,
{
    reveal(agree);
    reveal(crate::gone_lone::lone_last);
    let ys = log_acts(log, 1, log.len() as int, at, r, 0);
    let nw = ys + ss;
    assert(f1.skip(0) =~= f1);
    assert(w1 =~= nw);
    lemma_log_opened(log, 1, log.len() as int, at, r, 0);
    let j = choose|j: int| #![trigger a[j]] 0 <= j < e && j < a.len() && a[j] is Opened && (forall|i: int| 0 <= i < a.len() && i != j
            && (#[trigger] a[i]) is Opened && (j < i || a[i]->Opened_at == a[j]->Opened_at) ==> mild(a[i]))
        && (exists|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at) && (a[j]->Opened_p.kind is OneRtt ==> hs_complete(h, cfg, l, before_tick(a.take(j))))
        && (forall|f: int| 0 <= f < a[j]->Opened_p.frames.len() ==> !quic::conn::retires(#[trigger] a[j]->Opened_p.frames[f]));
    let i = choose|i: int| 0 <= i < j && (#[trigger] a[i]) is Opened && a[i]->Opened_at != a[j]->Opened_at;
    assert(a[j] == f1[j]);
    assert(a[i] == f1[i]);
    lemma_new_at(a, f1, 0, f1, nw, ys, ss, at, j);
    lemma_new_at(a, f1, 0, f1, nw, ys, ss, at, i);
    assert(dgram(h, a[i]) == dgram(h, a[j]));
}

/// The last packet processed had us retire nothing, if none of those the log took since `a` had such a frame.
pub(crate) proof fn lemma_new_last(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
        forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)),
    ensures
        got_pkts(a).len() <= got_pkts(b).len(),
        got_pkts(b).len() > got_pkts(a).len() ==> mild_frames(got_pkts(b).last().frames),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(b.take(a.len() as int) =~= b);
    } else {
        let d = b.drop_last();
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < d.len() implies (#[trigger] d[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames)) by {
            assert(d[i] == b[i]);
        }
        lemma_new_last(a, d);
        assert(b.last() == b[b.len() - 1]);
    }
}

/// A life of a view has an act.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_has_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        led_of(run, units, m).0.ls[j].acts.len() > 0,
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    lemma_led_heard(h, cfg, run, units, m);
    lemma_idled(h, cfg, run, units, m);
    reveal(idled_at);
    assert(w.who.contains_key(c));
    assert(ticks_ok(run[m].hist, w.ls[j])) by {
        reveal(world_ok);
    }
}

/// The acts of a view are its life's, without loss recovery's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_strip(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        viewed_tls(h, cfg, run, units, ls, k, c, j),
    ensures
        strip(whole_of(run, units, k)[j]) == strip(led_of(run, units, k).0.ls[j].acts),
        whole_of(run, units, k)[j].is_prefix_of(ls[j].acts),
{
    reveal(viewed_tls);
}

/// The slot's one estimate is `est`.
#[verifier::opaque]
pub(crate) open spec fn est_after(s: SpecSlot, est: SpecPathRtt) -> bool {
    same_est(s.q.h3s.conn.ld.now_state().v.rtt[0], est)
}

/// The slot's one estimate is the acts'.
#[verifier::opaque]
pub(crate) open spec fn est_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, s: SpecSlot, x: Addr) -> bool {
    let v = s.q.h3s.conn.ld.now_state().v;
    &&& v.cc.contains_key(0)
    &&& v.rtt.contains_key(0)
    &&& same_est(v.rtt[0], rtt(h, cfg, l, f, x))
}

/// Acts a call put after its packets': none opens a packet, none is loss recovery's.
#[verifier::opaque]
pub(crate) open spec fn said_only(ss: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened) && !is_rec(ss[v])
}

/// What a unit that heard added to the life and to the whole acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int) -> (res: (Seq<Act>, int, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        hears(run[m], units[m], run[m + 1], c),
        !(units[m] is Observe),
    ensures
        ({
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            let (w0, w1) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
            let (r1, at, r) = res;
            let log = run[m + 1].slots[c].q.log;
            &&& f0.is_prefix_of(f1)
            &&& crate::gone_spread::spread(f0, f1, log_acts(log, run[m].slots[c].q.log.len() as int, log.len() as int, at, r, w0.len()) + r1)
            &&& w1 == w0 + (log_acts(log, run[m].slots[c].q.log.len() as int, log.len() as int, at, r, w0.len()) + r1)
            &&& said_only(r1)
            &&& r == draw_ix(run[m].hist)
            &&& at == heard_at(run[m], units[m], led_of(run, units, m).0, c)
        }),
{
    hide(server_ok_run);
    reveal(said_only);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let f0 = whole_of(run, units, m)[j];
    lemma_went_on(h, cfg, run, units, m);
    let (r0, r1) = lemma_unit_parts(h, run[m], units[m], run[m + 1], w, w1, c, j);
    lemma_has_acts(h, cfg, run, units, m, c, j);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    // the unit heard, so it was no transmit
    assert(!crate::judged_run::ends_here(run[m], units[m], run[m + 1], w1, j)) by {
        reveal(hears);
    }
    assert(w1.ls[j].acts =~= w.ls[j].acts + (r0 + r1));
    assert(w1.ls[j].acts.skip(w.ls[j].acts.len() as int) =~= r0 + r1);
    assert forall|v: int| 0 <= v < r1.len() implies !((#[trigger] r1[v]) is Opened) && !is_rec(r1[v]) by {
        assert(is_said(r1[v]));
    }
    // A unit that ended the connection may weave recovery's acts in among its own.
    assert(crate::gone_spread::all_plain(r0 + r1) && forall|v: int| 0 <= v < (r0 + r1).len() ==> !((#[trigger] (r0 + r1)[v]) is Sent)) by {
        let log = run[m + 1].slots[c].q.log;
        let n = run[m].slots[c].q.log.len() as int;
        lemma_log_plain(log, n, log.len() as int, heard_at(run[m], units[m], w, c), draw_ix(run[m].hist), w.ls[j].acts.len());
        crate::gone_spread::lemma_log_unsent(log, n, log.len() as int, heard_at(run[m], units[m], w, c), draw_ix(run[m].hist), w.ls[j].acts.len());
    }
    lemma_unit_spread(h, cfg, run, units, m, c, j, r0, r1);
    crate::gone_spread::lemma_spread_head(f0, whole_of(run, units, m + 1)[j], r0 + r1);
    (r1, heard_at(run[m], units[m], w, c), draw_ix(run[m].hist))
}

/// The whole acts after a unit are those before, and then but for recovery's its own.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_strip(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        ({
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            let xs = led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int);
            &&& f0.is_prefix_of(f1)
            &&& strip(f1) == strip(f0) + strip(xs)
        }),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let f0 = whole_of(run, units, m)[j];
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_went_on(h, cfg, run, units, m);
    crate::slept::lemma_went_grows(h, run[m], units[m], run[m + 1], w, w1);
    assert(w.ls.len() <= w1.ls.len()) by {
        reveal(grows);
    }
    reveal(whole_next);
    assert(whole_of(run, units, m + 1) == whole_next(run[m], units[m], run[m + 1], w, w1, whole_of(run, units, m)));
    assert(j < whole_of(run, units, m).len()) by {
        crate::wrote::lemma_led_heard(h, cfg, run, units, m);
        reveal(wholes);
    }
    if crate::lives::led(w1, j) {
        crate::woven::lemma_one_strip(run[m], units[m], run[m + 1], crate::wrote::leader(w1, j), f0, xs);
    } else {
        crate::woven::lemma_put_all_strip(f0, xs);
    }
}

/// The unit's acts stand after the life's in their order, the first next to them: recovery's may be among them.
#[verifier::spinoff_prover]
proof fn lemma_unit_spread(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, r0: Seq<Act>, r1: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() > 0,
        !crate::judged_run::ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int) == r0 + r1,
        crate::gone_spread::all_plain(r0 + r1),
        forall|v: int| 0 <= v < (r0 + r1).len() ==> !((#[trigger] (r0 + r1)[v]) is Sent),
    ensures
        crate::gone_spread::spread(whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], r0 + r1),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let f0 = whole_of(run, units, m)[j];
    let f1 = whole_of(run, units, m + 1)[j];
    let xs = r0 + r1;
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    lemma_unit_strip(h, cfg, run, units, m, j);
    if xs.len() > 0 {
        assert(!is_rec(xs[0]));
        if crate::ending_heard::cuts_here(run[m], units[m], run[m + 1], w1, j) {
            let now = units[m]->Datagram_now;
            let e = run[m].slots[c].q.h3s.conn.ld;
            let z = crate::woven::cut_ld(run[m], now, run[m + 1], c);
            crate::gone_kept::lemma_cut_lead(run[m], now, run[m + 1], c);
            crate::gone_kept::lemma_woven_first(e, z, run[m + 1].slots[c].addrs, f0, xs);
            reveal(crate::gone_kept::after_first);
            assert(f1.take(f0.len() as int + 1) == f0.push(moved(f0, xs[0])));
            assert(f1[f0.len() as int] == f1.take(f0.len() as int + 1)[f0.len() as int]);
        } else {
            crate::gone_spread::lemma_put_head(f0, xs);
        }
    }
    crate::gone_spread::lemma_spread_intro(f0, f1, xs);
}

pub(crate) proof fn lemma_call_log(p: SpecQuicServer, q: SpecQuicServer, now: u64)
    requires
        ended_call(p, q, now),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        p.log.len() <= q.log.len() && q.log.take(p.log.len() as int) == p.log,
{
    quictls::qsg::cuts::lemma_ended_by(p, q, now);
    reveal(quictls::qsg::cuts::ended_by);
    reveal(quictls::api_spec::qs_held::log_ext);
}

/// The last packet processed had us retire nothing, if no new one had such a frame.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_new_retires(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c),
        ({
            let (a, b) = (run[m].slots[c].q.log, run[m + 1].slots[c].q.log);
            &&& a.len() <= b.len() && b.take(a.len() as int) == a
            &&& forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i] matches TlsCall::Got { p, .. } ==> mild_frames(p.frames))
        }),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m, c);
    crate::client_reset::lemma_view_told(h, cfg, run, units, m + 1, c);
    assert(quictls::api_spec::qs_link::pkts_told(p) && quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::client_reset::life_like);
    }
    lemma_new_last(p.log, q.log);
    assert(quictls::api_spec::qs_link::rx_pkts(p.h3s.conn) == got_pkts(p.log) && quictls::api_spec::qs_link::rx_pkts(q.h3s.conn) == got_pkts(q.log)) by {
        reveal(quictls::api_spec::qs_link::pkts_told);
    }
    let n = q.h3s.conn.rx_log.len() - 1;
    if q.h3s.conn.rx_log.len() > p.h3s.conn.rx_log.len() {
        assert(got_pkts(q.log)[n] == q.h3s.conn.rx_log.last().p);
        assert(mild_frames(q.h3s.conn.rx_log.last().p.frames));
    }
}

/// Unit `m`, that ended a connection which was there for a failure of TLS: what it took is mild.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_quiet_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, a: Seq<Act>, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        hears(run[m], units[m], run[m + 1], c),
        !(units[m] is Observe),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        mild_acts(a) || mild_last(h, a, e),
        agree(whole_of(run, units, m + 1)[j], a),
        e <= whole_of(run, units, m + 1)[j].len(),
    ensures
        ({
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
            &&& f0.is_prefix_of(f1) && mild_from(f1, f0.len() as int)
            &&& quictls::qsg::tls_rtt::quiet_from(q.log, p.log.len() as int)
            &&& !quictls::resets::last_retires(p.h3s.conn, q.h3s.conn)
        }),
{
    hide(server_ok_run);
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let (w0, w1) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
    lemma_view_strip(h, cfg, run, units, ls, m, c, j);
    lemma_view_strip(h, cfg, run, units, ls, m + 1, c, j);
    let (r1, at, r) = lemma_unit_step(h, cfg, run, units, m, c, j);
    lemma_call_log(p, q, run[m].last_now);
    reveal(said_only);
    lemma_new_mild(h, a, f0, f1, w0, w1, r1, q.log, p.log.len() as int, at, r, w0.len(), e);
    lemma_new_retires(h, cfg, run, units, m, c);
}

// =====================================================================================================================
// The connection at a view
// =====================================================================================================================

/// The connection's parameters of the client are what TLS answered with in `ev`.
pub(crate) open spec fn goes_by(q: SpecQuicServer, ev: Seq<SpecTlsEvent>) -> bool {
    q.h3s.conn.hs.peer_tp matches Some(p) ==> p@ == their_tp(ev)
}

pub(crate) proof fn lemma_goes_by(q: SpecQuicServer)
    requires
        quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls),
        ran_ok(q.log, q.tls),
    ensures
        goes_by(q, quictls::api_spec::qs_tls::answers(q.log)),
{
    hide(quic::tp::rfc_transport_params);
    crate::credit::lemma_params_same(quictls::api_spec::qs_tls::answers(q.log));
    assert(quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(ran_ok);
    }
}

/// ... so its max_ack_delay is no less than the one read, or than the default where that is more: a connection the parameters never reached
/// counts the default.
pub(crate) proof fn lemma_mad(q: SpecQuicServer, ev: Seq<SpecTlsEvent>)
    requires
        goes_by(q, ev),
    ensures
        q.h3s.conn.v_peer_mad_spec() >= floor_mad(ev),
{
    lemma_unfold_v_peer_mad_spec(q.h3s.conn);
}

pub(crate) proof fn lemma_stays_from(run: Seq<SpecServer>, c: ConnId, m: int, i: int)
    requires
        0 <= m < i < run.len(),
        run[m].slots.contains_key(c),
        stays(run, c, m + 1, i),
    ensures
        stays(run, c, m, i),
        stays(run, c, m, m + 1),
{
    assert forall|k: int| m <= k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {
        if k > m {
            assert(run[k].slots.contains_key(c));
        }
    }
}

/// A slot that was not open stays so, and hears no more of TLS's.
pub(crate) proof fn lemma_shut_log(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        run[k].slots[c].q.log == run[m].slots[c].q.log,
    decreases k - m,
{
    hide(server_ok_run);
    if m < k {
        let i = k - 1;
        assert(stays(run, c, m, i));
        lemma_shut_log(h, cfg, run, units, m, i, c);
        assert(stays(run, c, i, i));
        lemma_who_back(h, cfg, run, units, i, i, c);
        assert(run[k].slots.contains_key(c));
        crate::over::lemma_unit_ended(h, cfg, run, units, i);
        reveal(crate::over::unit_ended);
    }
}

/// What the view `k` says of the life of slot `c`, the whole one being `ls[j]`.
#[verifier::opaque]
pub(crate) open spec fn viewed_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int) -> bool {
    let (f, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
    &&& tls(h, cfg, ls[j], f) == tls_fold(cfg.chains, ls[j].tp, q.log)
    &&& q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp
    &&& ran_ok(q.log, q.tls)
    &&& strip(f) == strip(led_of(run, units, k).0.ls[j].acts) && starts(f) && f.is_prefix_of(ls[j].acts)
    &&& time_of(h, f) == run[k].last_now
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_viewed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
    ensures
        viewed_tls(h, cfg, run, units, ls, k, c, j),
{
    lemma_view_of_tls(h, cfg, run, units, ls, k, c, j, x);
    lemma_view_of_acts(h, cfg, run, units, ls, k, c, j, x);
    reveal(viewed_tls);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_of_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
    ensures
        ({
            let (f, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
            &&& tls(h, cfg, ls[j], f) == tls_fold(cfg.chains, ls[j].tp, q.log)
            &&& q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp
            &&& ran_ok(q.log, q.tls)
        }),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let w = led_of(run, units, k).0;
    let (fs, q) = (whole_of(run, units, k), run[k].slots[c].q);
    crate::resting::lemma_tps_back(h, cfg, run, units, ls, k, n);
    lemma_read_seen(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    assert(ls[j].tp == w.ls[j].tp);
    crate::home_unit::lemma_before_unit_tls(h, cfg, ls[j], run[k], w, fs, c);
    assert(slot_told(run[k].hist, run[k].cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_of_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
    ensures
        ({
            let f = whole_of(run, units, k)[j];
            &&& strip(f) == strip(led_of(run, units, k).0.ls[j].acts) && starts(f) && f.is_prefix_of(ls[j].acts)
            &&& time_of(h, f) == run[k].last_now
        }),
        starts(led_of(run, units, k).0.ls[j].acts),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let w = led_of(run, units, k).0;
    let fs = whole_of(run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(fs[j]) == strip(w.ls[j].acts) && starts(fs[j])) by {
        reveal(wholes);
    }
    lemma_wholes_upto(h, cfg, run, units, k, n);
    assert(0 <= j < fs.len()) by {
        reveal(wholes);
    }
    assert(fs[j].is_prefix_of(whole_of(run, units, n)[j]));
    assert(time_of(h, w.ls[j].acts) == run[k].last_now && starts(w.ls[j].acts)) by {
        lemma_idled(h, cfg, run, units, k);
        reveal(idled_at);
        assert(w.who.contains_key(c));
        assert(ticks_ok(run[k].hist, w.ls[j])) by {
            reveal(world_ok);
        }
    }
    lemma_blind(h, fs[j]);
    lemma_blind(h, w.ls[j].acts);
}

/// Calls that read no byte of TLS's leave it where it was.
pub(crate) proof fn lemma_deaf_fold(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
        quictls::qsg::unheard::deaf(a, b),
    ensures
        tls_fold(cfg, tp, b) == tls_fold(cfg, tp, a),
    decreases b.len(),
{
    hide(tls::server::spec_on_crypto);
    if a.len() < b.len() {
        let d = b.drop_last();
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert(quictls::qsg::unheard::deaf(a, d)) by {
            assert forall|i: int| a.len() <= i < d.len() implies !((#[trigger] d[i]) is Fed) && !(d[i] is Got) by {
                assert(d[i] == b[i]);
            }
        }
        lemma_deaf_fold(cfg, tp, a, d);
        assert(!(b[b.len() - 1] is Fed));
        assert(b.last() == b[b.len() - 1]);
        assert(tls_fold(cfg, tp, b) == tls_fold(cfg, tp, d));
    } else {
        assert(b.take(a.len() as int) =~= b);
    }
}

/// The call of unit `u` in which TLS failed, the connection of slot `c` open before it: one that hears, and that ends the connection.
pub(crate) open spec fn ended_call(p: SpecQuicServer, q: SpecQuicServer, now: u64) -> bool {
    &&& quictls::shut::call_at(p, q, now)
    &&& quictls::ends::ended_in(p.h3s.conn, q.h3s.conn, now, false)
    &&& quic::conn::conn_ld_ok(p.h3s.conn) && quic::conn::conn_ld_ok(q.h3s.conn)
    &&& quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_failing_call(cfg: Seq<SpecCertChain>, tp: Seq<u8>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        tls_fold(cfg, tp, old.slots[c].q.log).2 is None,
        tls_fold(cfg, tp, new.slots[c].q.log).2 is Some,
    ensures
        ended_call(old.slots[c].q, new.slots[c].q, old.last_now),
        hears(old, u, new, c),
        u is Datagram || u is Pump,
        !(u is Observe),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    if !hears(old, u, new, c) {
        lemma_unit_ended(old, u, new, c);
        assert(p.log.len() <= q.log.len() && q.log.take(p.log.len() as int) == p.log) by {
            reveal(crate::gone_kept::unit_ended);
            reveal(quictls::api_spec::qs_held::log_ext);
        }
        lemma_deaf_fold(cfg, tp, p.log, q.log);
        assert(false);
    }
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(delivered(old, c, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            assert(ended_call(p, q, now)) by {
                lemma_received_call(p, d, path, now, rnd, q, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            assert(e == c);
            assert(ended_call(p, q, now)) by {
                lemma_pumped_call(p, now, rnd, q, ev, prog);
            }
        },
        _ => {},
    }
}

pub(crate) proof fn lemma_received_call(p: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(p, d, path, now, rnd, q, ev),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        ended_call(p, q, now),
{
    quictls::ends::lemma_over_receive(p, d, path, now, rnd, q, ev);
    assert(quictls::shut::call_at(p, q, now));
    quictls::shut::lemma_shut(p, q, now);
    quictls::ends::lemma_ended_call(p.h3s.conn, q.h3s.conn, now, quictls::resets::tail_of(d), false);
    reveal(receive_step);
}

pub(crate) proof fn lemma_pumped_call(p: SpecQuicServer, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(p, now, rnd, q, ev, prog),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        ended_call(p, q, now),
{
    quictls::ends::lemma_over_pump(p, now, rnd, q, ev, prog);
    assert(quictls::shut::call_at(p, q, now));
    quictls::shut::lemma_shut(p, q, now);
    quictls::ends::lemma_ended_call(p.h3s.conn, q.h3s.conn, now, None, false);
    reveal(pump_step);
}

// =====================================================================================================================
// Its probe timeout
// =====================================================================================================================

/// The client's max_ack_delay, no more than the default: the floor of what the server's timer goes by.
pub(crate) open spec fn floor_mad(ev: Seq<SpecTlsEvent>) -> u64 {
    if their_mad(ev) <= 25_000 {
        their_mad(ev)
    } else {
        25_000
    }
}

/// A call that ended the open connection of `p`: its max_ack_delay is no less than the one TLS read, at most the default or read before.
pub(crate) proof fn lemma_mad_there(p: SpecQuicServer, q: SpecQuicServer, now: u64, was: Seq<SpecTlsEvent>, ev: Seq<SpecTlsEvent>)
    requires
        ended_call(p, q, now),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
        quictls::api_spec::qs_gone::timer_told(p),
        was == quictls::api_spec::qs_tls::answers(p.log),
        goes_by(q, ev),
        their_mad(ev) <= 25_000 || their_mad(ev) == their_mad(was),
    ensures
        q.h3s.conn.v_peer_mad_spec() >= their_mad(ev),
{
    if their_mad(ev) <= 25_000 {
        lemma_mad(q, ev);
    } else {
        quictls::cids::lemma_end_tp_stands(p, q, now);
        assert(p.h3s.conn.v_peer_mad_spec() == their_mad(was)) by {
            reveal(quictls::api_spec::qs_gone::timer_told);
            crate::home_log::lemma_tp_same(p.log);
        }
        lemma_unfold_v_peer_mad_spec(p.h3s.conn);
        lemma_unfold_v_peer_mad_spec(q.h3s.conn);
    }
}

/// The probe timeout the connection `b` of slot `n` has is no shorter than the initial round trip gives with the max_ack_delay of `ev`.
pub(crate) proof fn lemma_floor(n: SpecSlot, ev: Seq<SpecTlsEvent>, est: SpecPathRtt)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
        same_est(n.q.h3s.conn.ld.now_state().v.rtt[0], est),
        goes_by(n.q, ev),
    ensures
        n.q.h3s.conn.v_pto_spec() >= rtt_base(est, floor_mad(ev), PacketKind::OneRtt),
{
    lemma_pto_tail(n);
    lemma_mad(n.q, ev);
}

/// The same of a connection whose max_ack_delay is no less than that.
pub(crate) proof fn lemma_floor_by(n: SpecSlot, ev: Seq<SpecTlsEvent>, est: SpecPathRtt)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
        same_est(n.q.h3s.conn.ld.now_state().v.rtt[0], est),
        n.q.h3s.conn.v_peer_mad_spec() >= their_mad(ev),
    ensures
        n.q.h3s.conn.v_pto_spec() >= rtt_base(est, their_mad(ev), PacketKind::OneRtt),
{
    lemma_pto_tail(n);
}

/// TLS had not failed by the acts `f`, under one name (the rlimit of those who only hand it on).
#[verifier::opaque]
pub(crate) open spec fn unfailed_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>) -> bool {
    tls(h, cfg, l, f).2 is None
}

/// Before the call in which TLS failed: it had not, and the round trip was what the acts until then give.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_before_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
    ensures
        ({
            let p = run[m].slots[c].q;
            let v = p.h3s.conn.ld.now_state().v;
            let f0 = whole_of(run, units, m)[j];
            &&& tls_fold(cfg.chains, ls[j].tp, p.log).2 is None
            &&& v.rtt.contains_key(0) && v.cc.contains_key(0) && run[m].slots[c].addrs.contains_key(0)
            &&& same_est(v.rtt[0], rtt(h, cfg, ls[j], f0, x))
        }),
        unfailed_by(h, cfg, ls[j], whole_of(run, units, m)[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let p = run[m].slots[c].q;
    let l = ls[j];
    let f0 = whole_of(run, units, m)[j];
    assert(tls_fold(cfg.chains, l.tp, p.log).2 is None) by {
        lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
        crate::home_early::lemma_not_failed(h, cfg, run, units, m, c);
        reveal(viewed_tls);
        reveal(ran_ok);
    }
    assert(tls(h, cfg, l, f0) == tls_fold(cfg.chains, l.tp, p.log)) by {
        lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
        reveal(viewed_tls);
    }
    lemma_stayed_at(h, cfg, run, units, ls, m, n, j, x);
    crate::home_pto::lemma_seen_all(h, cfg, ls, run, units, m, c, x);
    let r = p.h3s.conn.ld;
    assert(r.now_state().v.rtt.contains_key(0) && r.now_state().v.cc.contains_key(0) && run[m].slots[c].addrs.contains_key(0) && r.now_state().v.rtt[0]
        == rtt(h, cfg, l, f0, x)) by {
        reveal(crate::home_pto::seen_all);
        reveal(crate::home_ack::stands);
        lemma_slot_zero();
        quic::api_spec::ld_path::lemma_homed(r, 0, r.steps.len() as int);
        assert(r.now_state() == r.at(r.steps.len() as int));
    }
    reveal(unfailed_by);
}

/// The call in which TLS failed left the round trip the acts up to the failure give, and had us retire nothing.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_call_rtt(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe) && !(units[m] is Timer),
        units[m] is Datagram || units[m] is Pump,
        ({
            let v = run[m].slots[c].q.h3s.conn.ld.now_state().v;
            &&& v.cc.contains_key(0)
            &&& v.rtt.contains_key(0)
            &&& same_est(v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m)[j], x))
        }),
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        quiet_end(h, cfg, ls[j], a, e),
        tls_failed_at(h, cfg, ls[j], a, e),
        agree(whole_of(run, units, m + 1)[j], a),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        same_est(run[m + 1].slots[c].q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
{
    hide(server_ok_run);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    if mild_acts(a) || mild_last(h, a, e) {
        lemma_quiet_new(h, cfg, run, units, ls, m, c, j, a, e);
        lemma_quiet_rtt(h, cfg, l, p, q, run[m].last_now, f0, f1, e, x);
    } else {
        assert(est_before(h, cfg, ls[j], whole_of(run, units, m)[j], run[m].slots[c], x)) by {
            reveal(est_before);
        }
        assert(crate::gone_tls_lone::lone_pre(h, cfg, run, units, ls, m, c, j, x, e, a)) by {
            reveal(crate::gone_tls_lone::lone_pre);
        }
        lemma_lone_call(h, cfg, run, units, ls, m, c, j, x, e, a);
    }
}

/// ... where no packet of it has such a frame.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_quiet_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecQuicServer, q: SpecQuicServer, now: u64, f0: Seq<Act>, f1: Seq<Act>, e: int, x: Addr)
    requires
        ended_call(p, q, now),
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
        quictls::qsg::tls_rtt::quiet_from(q.log, p.log.len() as int),
        f0.is_prefix_of(f1) && mild_from(f1, f0.len() as int),
        homebody(h, f1, x),
        f0.len() <= e <= f1.len(),
        p.h3s.conn.ld.now_state().v.rtt.contains_key(0),
        p.h3s.conn.ld.now_state().v.cc.contains_key(0),
        same_est(p.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, l, f0, x)),
    ensures
        same_est(q.h3s.conn.ld.now_state().v.rtt[0], rtt(h, cfg, l, f1.take(e), x)),
{
    quictls::qsg::tls_rtt::lemma_end_rtt_from(p, q, now);
    let b = f1.take(e);
    lemma_home_take(h, b, f1, x);
    assert(mild_from(b, f0.len() as int)) by {
        assert forall|v: int| f0.len() <= v < b.len() implies mild(#[trigger] b[v]) by {
            assert(b[v] == f1[v]);
        }
    }
    lemma_mild_rtt(h, cfg, l, b, f0.len() as int, x);
    assert(b.take(f0.len() as int) =~= f0);
}

/// The one packet a log took since `a` is the last it has.
pub(crate) proof fn lemma_last_got(a: Seq<TlsCall>, b: Seq<TlsCall>, k: int)
    requires
        a.len() <= k < b.len(),
        b.take(a.len() as int) == a,
        b[k] is Got,
        forall|i: int| k < i < b.len() ==> !((#[trigger] b[i]) is Got),
    ensures
        got_pkts(a).len() < got_pkts(b).len(),
        got_pkts(b).last() == b[k]->Got_p,
    decreases b.len(),
{
    let d = b.drop_last();
    if k == b.len() - 1 {
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        lemma_got_grows(a, d);
    } else {
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert(d[k] == b[k]);
        assert forall|i: int| k < i < d.len() implies !((#[trigger] d[i]) is Got) by {
            assert(d[i] == b[i]);
        }
        lemma_last_got(a, d, k);
        assert(b.last() == b[b.len() - 1]);
    }
}

pub(crate) proof fn lemma_got_grows(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        a.len() <= b.len(),
        b.take(a.len() as int) == a,
    ensures
        got_pkts(a).len() <= got_pkts(b).len(),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(b.take(a.len() as int) =~= b);
    } else {
        let d = b.drop_last();
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        lemma_got_grows(a, d);
    }
}

/// A unit that ended an open connection told the state it left.
pub(crate) proof fn lemma_there_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe) && !(units[m] is Timer),
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        !(units[m] is Transmit),
    ensures
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
{
    lemma_over(h, cfg, run, units, m, c);
    lemma_over(h, cfg, run, units, m + 1, c);
    // only a transmit or a timer closes an open one for good at once
    if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed {
        assert(unit_turn(run[m], units[m]));
        crate::gone_pn::lemma_dried_other(run[m], units[m], run[m + 1], c);
    }
    lemma_kept_first(run, units, m, c);
}

/// What the view says of the slot.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        viewed_tls(h, cfg, run, units, ls, k, c, j),
    ensures
        ({
            let q = run[k].slots[c].q;
            &&& tls(h, cfg, ls[j], whole_of(run, units, k)[j]) == tls_fold(cfg.chains, ls[j].tp, q.log)
            &&& q.tls.cfg == cfg.chains && q.tls.tp == ls[j].tp
            &&& ran_ok(q.log, q.tls)
        }),
{
    hide(tls);
    hide(tls_fold);
    reveal(viewed_tls);
}

/// ... from the two states: TLS's answers there, and the one path.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_floor_state(cs: Seq<SpecCertChain>, tp: Seq<u8>, p: SpecQuicServer, s1: SpecSlot, now: u64, was: Seq<SpecTlsEvent>,
    ev: Seq<SpecTlsEvent>, est: SpecPathRtt)
    requires
        ended_call(p, s1.q, now),
        p.h3s.conn.v_phase_spec() is Open,
        !(s1.q.h3s.conn.v_phase_spec() is Open),
        ran_ok(p.log, p.tls) && p.tls.cfg == cs && p.tls.tp == tp,
        ran_ok(s1.q.log, s1.q.tls) && s1.q.tls.cfg == cs && s1.q.tls.tp == tp,
        was == tls_fold(cs, tp, p.log).1,
        ev == tls_fold(cs, tp, s1.q.log).1,
        their_mad(ev) <= 25_000 || their_mad(ev) == their_mad(was),
        crate::slot_paths::slot_on_paths(s1),
        s1.addrs.contains_key(0),
        est_after(s1, est),
    ensures
        s1.q.h3s.conn.v_pto_spec() >= rtt_base(est, their_mad(ev), PacketKind::OneRtt),
{
    hide(tls_fold);
    lemma_goes_by(s1.q);
    lemma_answers(cs, tp, s1.q);
    lemma_answers(cs, tp, p);
    quictls::qsg::unheard::lemma_call_led(p, s1.q, now);
    lemma_mad_there(p, s1.q, now, was, ev);
    reveal(est_after);
    lemma_floor_by(s1, ev, est);
}

/// The slot holds its connection's paths.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_slot_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
{
    hide(server_ok_run);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    reveal(crate::slot_paths::slots_on_paths);
}

/// ... and after it.
/// ... its probe timeout.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_after_floor(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        run[m].slots[c].addrs.contains_key(0),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000 || their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1)
            == their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1),
        est_after(run[m + 1].slots[c], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x)),
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(rtt);
    hide(tls);
    hide(tls_fold);
    lemma_view_is(h, cfg, run, units, ls, m, c, j);
    lemma_view_is(h, cfg, run, units, ls, m + 1, c, j);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    lemma_cfg_upto(h, cfg, run, units, m + 1);
    let s1 = run[m + 1].slots[c];
    lemma_slot_at(h, cfg, run, units, m + 1, c);
    lemma_zero_kept(run[m], units[m], run[m + 1], c);
    lemma_floor_state(cfg.chains, l.tp, p, s1, run[m].last_now, tls(h, cfg, l, f0).1, tls(h, cfg, l, f1).1, rtt(h, cfg, l, f1.take(e), x));

}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_after_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe) && !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
        ({
            let v = run[m].slots[c].q.h3s.conn.ld.now_state().v;
            &&& v.rtt.contains_key(0) && v.cc.contains_key(0) && run[m].slots[c].addrs.contains_key(0)
            &&& same_est(v.rtt[0], rtt(h, cfg, ls[j], whole_of(run, units, m)[j], x))
        }),
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        quiet_end(h, cfg, ls[j], a, e),
        tls_failed_at(h, cfg, ls[j], a, e),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        units[m] is Datagram || units[m] is Pump,
        unfailed_by(h, cfg, ls[j], whole_of(run, units, m)[j]),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        agree(whole_of(run, units, m + 1)[j], a),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000 || their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1)
            == their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1),
        !(units[m] is Transmit),
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    reveal(unfailed_by);
    // the round trip it left
    lemma_call_rtt(h, cfg, run, units, ls, m, c, j, x, e, a);
    assert(est_after(run[m + 1].slots[c], rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x))) by {
        reveal(est_after);
    }
    lemma_after_floor(h, cfg, run, units, ls, m, c, j, x, e);
    // its period has its end
    lemma_there_told(h, cfg, run, units, m, c);
}

/// Acts after `f0` that are mild and forget no path leave the round trip to every address.
#[verifier::spinoff_prover]
proof fn lemma_mild_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, f0: Seq<Act>, f1: Seq<Act>, e: int, x: Addr)
    requires
        f0.is_prefix_of(f1),
        mild_from(f1, f0.len() as int),
        no_drop(f1),
        f0.len() <= e <= f1.len(),
    ensures
        same_est(rtt(h, cfg, l, f1.take(e), x), rtt(h, cfg, l, f0, x)),
{
    let b = f1.take(e);
    assert(mild_from(b, f0.len() as int)) by {
        assert forall|k: int| f0.len() <= k < b.len() implies mild(#[trigger] b[k]) by {
            assert(b[k] == f1[k]);
        }
    }
    assert forall|k: int| f0.len() <= k < b.len() implies !(#[trigger] b[k] is Dropped) by {
        assert(b[k] == f1[k]);
    }
    lemma_mild_any(h, cfg, l, b, f0.len() as int, x);
    assert(b.take(f0.len() as int) =~= f0);
}

/// A path of the slot before the unit whose estimate is the one the acts give where they have the connection when TLS fails: the path to
/// there, or, with no packet that moved an estimate, path 0.
proof fn lemma_road_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int,
    a: Seq<Act>) -> (road: Option<Addr>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        no_drop(whole_of(run, units, m + 1)[j]),
        agree(whole_of(run, units, m + 1)[j], a),
        0 <= e <= whole_of(run, units, m + 1)[j].len(),
    ensures
        ({
            let b = whole_of(run, units, m + 1)[j].take(e);
            let x = current_path(h, cfg, ls[j], b);
            &&& road matches Some(y) ==> run[m].slots[c].addrs.contains_value(y) && same_est(rtt(h, cfg, ls[j], b, y), rtt(h, cfg, ls[j], b, x))
            &&& road is None ==> !run[m].slots[c].addrs.contains_value(x) && !mild_acts(a)
        }),
{
    hide(server_ok_run);
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    let b = f1.take(e);
    let x = current_path(h, cfg, l, b);
    if run[m].slots[c].addrs.contains_value(x) {
        Some(x)
    } else if mild_acts(a) {
        assert(run[m].slots[c].addrs.contains_key(0)) by {
            crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m);
            reveal(crate::slot_paths::slots_on_paths);
        }
        let y = run[m].slots[c].addrs[0];
        assert(mild_acts(f1)) by {
            reveal(agree);
            assert forall|k: int| 0 <= k < f1.len() implies mild(#[trigger] f1[k]) by {
                if f1[k] is Opened {
                    assert(a[k] == f1[k]);
                }
            }
        }
        lemma_mild_init(h, cfg, l, b, f1, x);
        lemma_mild_init(h, cfg, l, b, f1, y);
        Some(y)
    } else {
        None
    }
}

/// ... and after it, wherever the client had moved to: the slot's path to where the acts have the connection when TLS fails carries the
/// round trip the acts give that address (`rtts_at`), mild packets leave it (`lemma_end_rtt_at`, `lemma_mild_any`), and the server's probe
/// timeout is no shorter than any of its paths' (RFC 9002 §6.2.1; `lemma_pto_has`).
#[verifier::spinoff_prover]
proof fn lemma_moved_after_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int,
    e: int, a: Seq<Act>, road: Option<Addr>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe) && !(units[m] is Timer) && !(units[m] is Transmit),
        run[m + 1].last_now == run[m].last_now,
        rtts_at(h, cfg, ls, run, units, m, c),
        no_drop(whole_of(run, units, m + 1)[j]),
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        mild_acts(a) || mild_last(h, a, e),
        agree(whole_of(run, units, m + 1)[j], a),
        0 <= e <= whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m)[j].len() <= e,
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000 || their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1)
            == their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1),
        road matches Some(y) ==> run[m].slots[c].addrs.contains_value(y) && ({
            let b = whole_of(run, units, m + 1)[j].take(e);
            same_est(rtt(h, cfg, ls[j], b, y), rtt(h, cfg, ls[j], b, current_path(h, cfg, ls[j], b)))
        }),
    ensures
        ({
            let b = whole_of(run, units, m + 1)[j].take(e);
            // where a path of the slot had the estimate that the acts give where they have the connection
            road is Some ==> run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], b, current_path(h, cfg, ls[j], b)), their_mad(tls(h, cfg, ls[j],
                whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
        }),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let l = ls[j];
    let f0 = whole_of(run, units, m)[j];
    let f1 = whole_of(run, units, m + 1)[j];
    let x = current_path(h, cfg, l, f1.take(e));
    if road is None {
        lemma_quiet_new(h, cfg, run, units, ls, m, c, j, a, e);
        lemma_cfg_upto(h, cfg, run, units, m + 1);
        lemma_there_told(h, cfg, run, units, m, c);
        return;
    }
    let y = road->0;
    let pa = choose|pa: PathId| run[m].slots[c].addrs.contains_key(pa) && run[m].slots[c].addrs[pa] == y;
    let z = path_slot(pa);
    let v = p.h3s.conn.ld.now_state().v;
    assert(v.rtt.contains_key(z) && v.cc.contains_key(z) && v.rtt[z] == rtt(h, cfg, l, f0, y)) by {
        reveal(rtts_at);
    }
    // the acts after it say which packets it took
    lemma_cfg_upto(h, cfg, run, units, m + 1);
    lemma_quiet_new(h, cfg, run, units, ls, m, c, j, a, e);
    quictls::qsg::tls_rtt::lemma_end_rtt_at(p, q, run[m].last_now, z);
    lemma_goes_by(q);
    // its period has its end
    lemma_there_told(h, cfg, run, units, m, c);
    let b = f1.take(e);
    lemma_mild_since(h, cfg, l, f0, f1, e, y);
    assert(tls(h, cfg, l, f1).1 == quictls::api_spec::qs_tls::answers(q.log)) by {
        lemma_answers(cfg.chains, l.tp, q);
    }
    assert(tls(h, cfg, l, f0).1 == quictls::api_spec::qs_tls::answers(p.log)) by {
        lemma_answers(cfg.chains, l.tp, p);
    }
    lemma_mad_there(p, q, run[m].last_now, tls(h, cfg, l, f0).1, tls(h, cfg, l, f1).1);
    let s1 = run[m + 1].slots[c];
    assert(crate::slot_paths::slot_on_paths(s1)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    crate::gone_paths::lemma_addr_kept(run[m], units[m], run[m + 1], c, pa);
    crate::gone_paths::lemma_pto_has(s1, pa);
}

/// Entries of the log are packets and calls of TLS: none is a datagram sent, or a step of loss recovery.
pub(crate) proof fn lemma_log_none_sent(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !((#[trigger] log_acts(log, n, k, at, r, m)[v]) is Sent) && !is_rec(
            log_acts(log, n, k, at, r, m)[v]),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_none_sent(log, n, k - 1, at, r, m);
    }
}

/// Acts whose stripped are `ys`, with no datagram sent, and then `z`, with no packet opened, open none after one sent.
pub(crate) proof fn lemma_sent_last(t: Seq<Act>, ys: Seq<Act>, z: Seq<Act>, i: int, j: int)
    requires
        0 <= i < j < t.len(),
        strip(t) == ys + z,
        forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Sent),
        forall|v: int| 0 <= v < z.len() ==> !((#[trigger] z[v]) is Opened),
        t[i] is Sent && t[j] is Opened,
    ensures
        false,
{
    let (b, c) = (t.take(i + 1), t.skip(i + 1));
    assert(t =~= b + c);
    lemma_strip_cat(b, c);
    let v = strip(b).len() - 1;
    assert(b.last() == t[i]);
    assert(strip(b) == strip(b.drop_last()).push(blank(t[i])));
    assert(strip(t)[v] == strip(b)[v]);
    assert(c[j - i - 1] == t[j]);
    let u = lemma_strip_has(c, j - i - 1);
    assert(strip(t)[v + 1 + u] == strip(c)[u]);
    assert(strip(t)[v] is Sent && strip(t)[v + 1 + u] is Opened);
    assert(strip(t).len() == ys.len() + z.len());
    if v < ys.len() {
        assert(strip(t)[v] == ys[v]);
    } else {
        let w = v + 1 + u - ys.len();
        assert(strip(t)[v + 1 + u] == z[w]);
    }
}

/// The acts a unit added, `ys` of the log and then `r1`, open no packet after a datagram they sent.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_new(f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ys: Seq<Act>, r1: Seq<Act>, i: int, j: int)
    requires
        f0.is_prefix_of(f1),
        f0.len() <= i < j < f1.len(),
        strip(f0) == strip(w0),
        strip(f1) == strip(w1),
        w1 == w0 + (ys + r1),
        forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Sent) && !is_rec(ys[v]),
        forall|v: int| 0 <= v < r1.len() ==> !((#[trigger] r1[v]) is Opened),
        f1[i] is Sent && f1[j] is Opened,
    ensures
        false,
{
    let k0 = f0.len() as int;
    let t = f1.skip(k0);
    let nw = ys + r1;
    assert(strip(t) == strip(nw)) by {
        assert(f1 =~= f0 + t);
        lemma_strip_cat(f0, t);
        lemma_strip_cat(w0, nw);
        assert(strip(t) =~= strip(f1).skip(strip(f0).len() as int));
        assert(strip(nw) =~= strip(w1).skip(strip(w0).len() as int));
    }
    lemma_strip_cat(ys, r1);
    lemma_strip_none(ys);
    let z = strip(r1);
    assert forall|v: int| 0 <= v < z.len() implies !((#[trigger] z[v]) is Opened) by {
        let u = lemma_strip_from(r1, v);
    }
    assert(t[i - k0] == f1[i] && t[j - k0] == f1[j]);
    lemma_sent_last(t, strip(ys), z, i - k0, j - k0);
}

/// Parameters read before the last datagram were read before the unit that added it, whose acts are `ys` of the log and `r1`.
pub(crate) proof fn lemma_read_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, f0: Seq<Act>, f1: Seq<Act>, w0: Seq<Act>, w1: Seq<Act>, ys: Seq<Act>, r1: Seq<Act>, e: int)
    requires
        f0.is_prefix_of(f1),
        f1.is_prefix_of(l.acts),
        0 < e <= f1.len() && f0.len() <= e,
        e < l.acts.len(),
        strip(f0) == strip(w0),
        strip(f1) == strip(w1),
        w1 == w0 + (ys + r1),
        forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Sent) && !is_rec(ys[v]),
        forall|v: int| 0 <= v < r1.len() ==> !((#[trigger] r1[v]) is Opened),
        read_before(h, cfg, l, l.acts.drop_last(), e),
    ensures
        their_mad(tls(h, cfg, l, l.acts.drop_last().take(e)).1) == their_mad(tls(h, cfg, l, f0).1),
{
    hide(tls);
    reveal(read_before);
    let a = l.acts.drop_last();
    let (n, j) = choose|n: int, j: int| #![trigger a[n - 1], a[j]]
        0 < n <= j < e && j < a.len() && a[n - 1] is Sent && a[j] is Opened
            && forall|k: int| n <= k <= e ==> their_mad(#[trigger] tls(h, cfg, l, a.take(k)).1) == their_mad(tls(h, cfg, l, a.take(e)).1);
    let k0 = f0.len() as int;
    assert(n <= k0) by {
        if n > k0 {
            assert(a[n - 1] == f1[n - 1] && a[j] == f1[j]) by {
                assert(f1[n - 1] == l.acts[n - 1] && f1[j] == l.acts[j]);
            }
            lemma_sent_new(f0, f1, w0, w1, ys, r1, n - 1, j);
        }
    }
    assert(a.take(k0) =~= f0) by {
        assert forall|v: int| 0 <= v < k0 implies a[v] == f0[v] by {
            assert(f1[v] == f0[v] && f1[v] == l.acts[v]);
        }
    }
    assert(their_mad(tls(h, cfg, l, a.take(k0)).1) == their_mad(tls(h, cfg, l, a.take(e)).1));
}

/// Acts with no step of loss recovery are their own stripped, but for where each stands.
pub(crate) proof fn lemma_strip_none(a: Seq<Act>)
    requires
        forall|v: int| 0 <= v < a.len() ==> !((#[trigger] a[v]) is Sent) && !is_rec(a[v]),
    ensures
        forall|v: int| 0 <= v < strip(a).len() ==> !((#[trigger] strip(a)[v]) is Sent),
{
    assert forall|v: int| 0 <= v < strip(a).len() implies !((#[trigger] strip(a)[v]) is Sent) by {
        let i = lemma_strip_from(a, v);
    }
}

/// What a unit said opens nothing.
proof fn lemma_said_unopened(r1: Seq<Act>)
    requires
        said_only(r1),
    ensures
        forall|v: int| 0 <= v < r1.len() ==> !((#[trigger] r1[v]) is Opened),
{
    reveal(said_only);
}

/// The whole acts of both views strip to the plain ones, and the log's new calls send and receive nothing.
#[verifier::spinoff_prover]
proof fn lemma_there_strips(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, at: int, r: int)
    requires
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
    ensures
        ({
            let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
            let ys = log_acts(q.log, p.log.len() as int, q.log.len() as int, at, r, led_of(run, units, m).0.ls[j].acts.len());
            &&& strip(whole_of(run, units, m)[j]) == strip(led_of(run, units, m).0.ls[j].acts)
            &&& strip(whole_of(run, units, m + 1)[j]) == strip(led_of(run, units, m + 1).0.ls[j].acts)
            &&& forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Sent) && !is_rec(ys[v])
        }),
{
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    lemma_view_strip(h, cfg, run, units, ls, m, c, j);
    lemma_view_strip(h, cfg, run, units, ls, m + 1, c, j);
    lemma_log_none_sent(q.log, p.log.len() as int, q.log.len() as int, at, r, led_of(run, units, m).0.ls[j].acts.len());
}

/// ... the case of a delay over 25 ms: it was read before (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_there_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int,
    r1: Seq<Act>, at: int, r: int)
    requires
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        0 < e < ls[j].acts.len(),
        read_before(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        whole_of(run, units, m)[j].is_prefix_of(whole_of(run, units, m + 1)[j]),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        whole_of(run, units, m)[j].len() <= e <= whole_of(run, units, m + 1)[j].len(),
        led_of(run, units, m + 1).0.ls[j].acts == led_of(run, units, m).0.ls[j].acts + (log_acts(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int,
            run[m + 1].slots[c].q.log.len() as int, at, r, led_of(run, units, m).0.ls[j].acts.len()) + r1),
        said_only(r1),
    ensures
        their_mad(tls(h, cfg, ls[j], ls[j].acts.drop_last().take(e)).1) == their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1),
{
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let (w0, w1) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
    let ys = log_acts(q.log, p.log.len() as int, q.log.len() as int, at, r, w0.len());
    lemma_there_strips(h, cfg, run, units, ls, m, c, j, at, r);
    lemma_said_unopened(r1);
    lemma_read_there(h, cfg, l, f0, f1, w0, w1, ys, r1, e);
}

/// A connection that was there reads by the end a max_ack_delay at most the default, or the one it had before the unit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_there_mad(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int,
    r1: Seq<Act>, at: int, r: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        ls[j].acts.len() > 0,
        whole_of(run, units, m)[j].is_prefix_of(whole_of(run, units, m + 1)[j]),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        whole_of(run, units, m)[j].len() <= e <= whole_of(run, units, m + 1)[j].len(),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        led_of(run, units, m + 1).0.ls[j].acts == led_of(run, units, m).0.ls[j].acts + (log_acts(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int,
            run[m + 1].slots[c].q.log.len() as int, at, r, led_of(run, units, m).0.ls[j].acts.len()) + r1),
        said_only(r1),
    ensures
        ({
            let l = ls[j];
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            their_mad(tls(h, cfg, l, f1).1) <= 25_000 || their_mad(tls(h, cfg, l, f1).1) == their_mad(tls(h, cfg, l, f0).1)
        }),
{
    hide(server_ok_run);
    let l = ls[j];
    let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    lemma_failed_same(h, cfg, l, f1, e);
    if !(their_mad(tls(h, cfg, l, f1).1) <= 25_000) {
        lemma_there_over(h, cfg, run, units, ls, m, c, j, e, r1, at, r);
    }
}

/// What TLS read by the failure it keeps.
pub(crate) proof fn lemma_failed_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, e: int)
    requires
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        l.acts.len() > 0,
        f.is_prefix_of(l.acts),
        e <= f.len(),
    ensures
        tls(h, cfg, l, f) == tls(h, cfg, l, l.acts.drop_last().take(e)),
{
    let a = l.acts.drop_last();
    assert(a.take(e) =~= f.take(e)) by {
        assert forall|v: int| 0 <= v < e implies a[v] == f[v] by {
            assert(f[v] == l.acts[v]);
        }
    }
    lemma_stopped(h, cfg, l, f, e);
}

/// A first datagram's connection did what its log says, and then what HTTP/3 said.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_born_log(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int) -> (res: (Seq<Act>, Seq<Act>))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
    ensures
        ({
            let (ys, ss) = res;
            &&& led_of(run, units, m + 1).0.ls[j].acts == ys + ss
            &&& forall|v: int| 0 <= v < ys.len() ==> !((#[trigger] ys[v]) is Sent) && !is_rec(ys[v])
            &&& forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened)
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[m], run[m + 1]);
    let q = new.slots[c].q;
    lemma_unit_of(h, cfg, run, units, m);
    lemma_born_is(old, units[m], new, led_of(run, units, m).0, c);
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, units[m], new, c);
    let (ss, at, rd) = lemma_born_step(h, cfg, run, units, m, c, j, d, now, r, tp, ev);
    let ys = log_acts(q.log, 1, q.log.len() as int, at, rd, 0);
    lemma_log_none_sent(q.log, 1, q.log.len() as int, at, rd, 0);
    assert(led_of(run, units, m + 1).0.ls[j].acts =~= ys + ss);
    (ys, ss)
}

/// A first datagram's acts set no `max_ack_delay` before TLS failed: the client's is what it is when none was read.
#[verifier::spinoff_prover]
proof fn lemma_read_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        read_before(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        0 < e < ls[j].acts.len(),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        e <= whole_of(run, units, m + 1)[j].len(),
    ensures
        their_mad(tls(h, cfg, ls[j], ls[j].acts.drop_last().take(e)).1) == 25_000,
{
    hide(server_ok_run);
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    let (ys, ss) = lemma_born_log(h, cfg, run, units, m, c, j);
    let w1 = led_of(run, units, m + 1).0.ls[j].acts;
    let none = Seq::<Act>::empty();
    lemma_view_strip(h, cfg, run, units, ls, m + 1, c, j);
    assert(w1 =~= none + (ys + ss));
    lemma_read_there(h, cfg, l, none, f1, none, w1, ys, ss, e);
    lemma_mad_of_none(h, cfg, l);
}

/// A first datagram's connection reads no max_ack_delay over the default: we sent nothing before its packets.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_born_mad(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        ls[j].acts.len() > 0,
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        e <= whole_of(run, units, m + 1)[j].len(),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
{
    hide(server_ok_run);
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_failed_same(h, cfg, l, f1, e);
    if !(their_mad(tls(h, cfg, l, f1).1) <= 25_000) {
        assert(read_before(h, cfg, l, l.acts.drop_last(), e) && 0 < e < l.acts.len());
        lemma_read_none(h, cfg, run, units, ls, m, c, j, e);
    }
}

/// Before any act TLS has no parameters of the client's, so its max_ack_delay is the default (split for the rlimit).
proof fn lemma_mad_of_none(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        their_mad(tls(h, cfg, l, Seq::<Act>::empty()).1) == 25_000,
{
    reveal_with_fuel(crate::master::handshake::peer_params, 1);
}

/// The call's packets leave the client's max_ack_delay as it was, or make it the default at most.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_there_params(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        hears(run[m], units[m], run[m + 1], c),
        !(units[m] is Observe),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        e <= whole_of(run, units, m + 1)[j].len(),
        unfailed_by(h, cfg, ls[j], whole_of(run, units, m)[j]),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        whole_of(run, units, m)[j].len() <= e,
        ({
            let l = ls[j];
            let (f0, f1) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            their_mad(tls(h, cfg, l, f1).1) <= 25_000 || their_mad(tls(h, cfg, l, f1).1) == their_mad(tls(h, cfg, l, f0).1)
        }),
{
    hide(server_ok_run);
    reveal(unfailed_by);
    let step = lemma_unit_step(h, cfg, run, units, m, c, j);
    lemma_failed_past(h, cfg, ls[j], whole_of(run, units, m + 1)[j], whole_of(run, units, m)[j], e);
    lemma_there_mad(h, cfg, run, units, ls, m, c, j, e, step.0, step.1, step.2);
}

/// The end of `lemma_there`: the round trip before the call, the parameters it left, and the period (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_there_rest(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int, a: Seq<Act>)
    requires
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        a == ls[j].acts.drop_last(),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        run[m + 1].last_now == run[m].last_now,
        hears(run[m], units[m], run[m + 1], c),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        quiet_end(h, cfg, ls[j], a, e),
        tls_failed_at(h, cfg, ls[j], a, e),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        units[m] is Datagram || units[m] is Pump,
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        agree(whole_of(run, units, m + 1)[j], a),
        homebody(h, whole_of(run, units, m + 1)[j], x),
        0 <= e <= whole_of(run, units, m + 1)[j].len(),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        !(units[m] is Transmit),
        !(units[m] is Timer),
{
    hide(server_ok_run);
    lemma_before_call(h, cfg, run, units, ls, m, c, j, x);
    lemma_there_params(h, cfg, run, units, ls, m, c, j, e);
    lemma_after_there(h, cfg, run, units, ls, m, c, j, x, e, a);
}

/// A connection that was there, at view `m`, when TLS failed in unit `m`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        quiet_end(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        one_address(h, ls[j], x),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Transmit),
        !(units[m] is Timer),
{
    hide(server_ok_run);
    let l = ls[j];
    assert(tls_fold(cfg.chains, l.tp, run[m + 1].slots[c].q.log).2 is Some) by {
        reveal(viewed_tls);
    }
    assert(tls_fold(cfg.chains, l.tp, run[m].slots[c].q.log).2 is None) by {
        lemma_before_call(h, cfg, run, units, ls, m, c, j, x);
    }
    lemma_unit_of(h, cfg, run, units, m);
    lemma_failing_call(cfg.chains, l.tp, run[m], units[m], run[m + 1], c);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
    let a = l.acts.drop_last();
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_viewed(h, cfg, run, units, ls, m, c, j, x);
    assert(f1.is_prefix_of(l.acts) && tls(h, cfg, l, f1).2 is Some) by {
        reveal(viewed_tls);
    }
    lemma_whole_home(h, l, f1, x);
    lemma_failed_there(h, cfg, l, f1, e);
    lemma_there_rest(h, cfg, run, units, ls, m, c, j, x, e, a);
}

/// The call in which TLS failed, of a connection that was there.
#[verifier::spinoff_prover]
proof fn lemma_moved_called(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        tls(h, cfg, ls[j], whole_of(run, units, m)[j]).2 is None,
        whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, m, c, j),
        hears(run[m], units[m], run[m + 1], c),
        ended_call(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
        !(units[m] is Transmit),
{
    hide(server_ok_run);
    let l = ls[j];
    lemma_viewed(h, cfg, run, units, ls, m, c, j, arbitrary());
    assert(tls_fold(cfg.chains, l.tp, run[m].slots[c].q.log).2 is None && tls(h, cfg, l, whole_of(run, units, m)[j]).2 is None) by {
        crate::home_early::lemma_not_failed(h, cfg, run, units, m, c);
        reveal(viewed_tls);
        reveal(ran_ok);
    }
    assert(tls_fold(cfg.chains, l.tp, run[m + 1].slots[c].q.log).2 is Some) by {
        reveal(viewed_tls);
    }
    lemma_unit_of(h, cfg, run, units, m);
    lemma_failing_call(cfg.chains, l.tp, run[m], units[m], run[m + 1], c);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
    assert(whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts)) by {
        reveal(viewed_tls);
    }
}

/// ... wherever the client had moved.
#[verifier::spinoff_prover]
proof fn lemma_moved_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        mild_acts(ls[j].acts.drop_last()) || mild_last(h, ls[j].acts.drop_last(), e),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        rtts_at(h, cfg, ls, run, units, m, c),
        no_drop(whole_of(run, units, m + 1)[j]),
    ensures
        ({
            let b = whole_of(run, units, m + 1)[j].take(e);
            run[m].slots[c].addrs.contains_value(current_path(h, cfg, ls[j], b)) || mild_acts(ls[j].acts.drop_last()) ==> run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], b, current_path(h, cfg, ls[j], b)), their_mad(tls(h, cfg, ls[j],
                whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
        }),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
{
    hide(server_ok_run);
    let l = ls[j];
    lemma_moved_called(h, cfg, run, units, ls, m, c, j);
    let a = l.acts.drop_last();
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_born_prefix(h, cfg, ls, f1, j, e);
    lemma_failed_there(h, cfg, l, f1, e);
    let _step = lemma_unit_step(h, cfg, run, units, m, c, j);
    lemma_failed_past(h, cfg, l, f1, whole_of(run, units, m)[j], e);
    lemma_there_mad(h, cfg, run, units, ls, m, c, j, e, _step.0, _step.1, _step.2);
    let road = lemma_road_there(h, cfg, run, units, ls, m, c, j, e, a);
    lemma_moved_after_there(h, cfg, run, units, ls, m, c, j, e, a, road);
}

proof fn lemma_home_no_drop(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
    ensures
        no_drop(a),
{
    reveal(homebody);
    assert forall|v: int| 0 <= v < a.len() implies !((#[trigger] a[v]) is Dropped) by {
        assert(home_act(h, a[v], x));
    }
}

/// Acts of the life's first are of its one address.
pub(crate) proof fn lemma_whole_home(h: Seq<Ev>, l: Life, f: Seq<Act>, x: Addr)
    requires
        one_address(h, l, x),
        l.acts.len() > 0 && l.acts.last() is Gone,
        f.is_prefix_of(l.acts),
    ensures
        homebody(h, f, x),
        agree(f, l.acts.drop_last()),
{
    reveal(homebody);
    reveal(agree);
    assert forall|v: int| 0 <= v < f.len() implies home_act(h, #[trigger] f[v], x) by {
        assert(f[v] == l.acts[v]);
    }
    assert forall|v: int| 0 <= v < f.len() && v < l.acts.drop_last().len() implies l.acts.drop_last()[v] == #[trigger] f[v] by {
        assert(f[v] == l.acts[v]);
    }
    assert forall|v: int| 0 <= v < f.len() && (#[trigger] f[v]) is Opened implies v < l.acts.drop_last().len() by {
        assert(f[v] == l.acts[v]);
    }
}

/// The acts that show the failure hold the first `e`, and those that do not end before them.
pub(crate) proof fn lemma_failed_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, e: int)
    requires
        l.acts.len() > 0 && l.acts.last() is Gone,
        f.is_prefix_of(l.acts),
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        tls(h, cfg, l, f).2 is Some,
    ensures
        e <= f.len(),
{
    let a = l.acts.drop_last();
    if f.len() < e {
        assert(f =~= a.take(f.len() as int));
        lemma_failed_ends(h, cfg, l, f);
    }
}

pub(crate) proof fn lemma_failed_past(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, f0: Seq<Act>, e: int)
    requires
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        l.acts.len() > 0 && l.acts.last() is Gone,
        f0.is_prefix_of(f),
        f.is_prefix_of(l.acts),
        e <= f.len(),
        tls(h, cfg, l, f0).2 is None,
    ensures
        f0.len() <= e,
{
    let a = l.acts.drop_last();
    if e < f0.len() {
        assert(f0.take(e) =~= a.take(e)) by {
            assert forall|v: int| 0 <= v < e implies f0[v] == a[v] by {
                assert(f0[v] == f[v]);
                assert(f[v] == l.acts[v]);
            }
        }
        lemma_stopped(h, cfg, l, f0, e);
    }
}

pub(crate) proof fn lemma_answers(cs: Seq<SpecCertChain>, tp: Seq<u8>, q: SpecQuicServer)
    requires
        ran_ok(q.log, q.tls),
        q.tls.cfg == cs && q.tls.tp == tp,
    ensures
        tls_fold(cs, tp, q.log).1 == quictls::api_spec::qs_tls::answers(q.log),
{
    reveal(ran_ok);
}

/// The connection at view `k`, by the acts until then: no packet its log says was taken had such a frame.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_after_call(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].cfg.chains == cfg.chains,
        mild_acts(whole_of(run, units, k)[j]),
        viewed_tls(h, cfg, run, units, ls, k, c, j),
    ensures
        quictls::qsg::born_rtt::quiet_log(run[k].slots[c].q.log),
        run[k].slots[c].q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(run[k].slots[c].q.h3s.conn.rx_log.last()),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let w = led_of(run, units, k).0;
    let f = whole_of(run, units, k)[j];
    lemma_mild_strip(f, w.ls[j].acts);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    let q = run[k].slots[c].q;
    assert(told_by(h, run[k].cfg.chains, w.ls[j], q.log) && quictls::api_spec::qs_link::pkts_told(q)) by {
        reveal(crate::client_reset::life_like);
    }
    lemma_mild_told(h, cfg, w.ls[j], q);
}

/// With no ACK in any packet the round trip is the initial one.
pub(crate) proof fn lemma_mild_init(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, f: Seq<Act>, x: Addr)
    requires
        mild_acts(f),
        no_drop(f),
        b.is_prefix_of(f),
    ensures
        same_est(rtt(h, cfg, l, b, x), rtt_init()),
{
    assert forall|v: int| 0 <= v < b.len() implies !(#[trigger] b[v] is Dropped) by {
        assert(b[v] == f[v]);
    }
    assert(mild_from(b, 0)) by {
        assert forall|v: int| 0 <= v < b.len() implies mild(#[trigger] b[v]) by {
            assert(b[v] == f[v]);
        }
    }
    lemma_mild_any(h, cfg, l, b, 0, x);
    assert(b.take(0) =~= Seq::<Act>::empty());
}

/// A first datagram's connection that TLS refused: every packet of it was mild.
#[verifier::spinoff_prover]
proof fn lemma_born_mild(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int,
    d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        accepted_ok(d, 0, now, r, tp, Some(run[m + 1].slots[c].q), ev),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        quiet_end(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        ({
            let f1 = whole_of(run, units, m + 1)[j];
            &&& mild_acts(f1)
            &&& ls[j].acts.drop_last().take(e).is_prefix_of(f1)
        }),
{
    hide(server_ok_run);
    let q = run[m + 1].slots[c].q;
    let l = ls[j];
    let a = l.acts.drop_last();
    let f1 = whole_of(run, units, m + 1)[j];
    let w1 = led_of(run, units, m + 1).0.ls[j].acts;
    lemma_view_strip(h, cfg, run, units, ls, m + 1, c, j);
    lemma_born_prefix(h, cfg, ls, f1, j, e);
    let (ss, at, rd) = lemma_born_step(h, cfg, run, units, m, c, j, d, now, r, tp, ev);
    let e0 = Seq::<Act>::empty();
    assert(e0.is_prefix_of(f1));
    if crate::gone_lone::lone_last(h, cfg, l, a, e) {
        lemma_born_not_lone(h, cfg, l, a, f1, w1, ss, q.log, at, rd, e);
    }
    lemma_new_mild(h, a, e0, f1, e0, w1, ss, q.log, 1, at, rd, 0, e);
    lemma_born_all(f1, q.log);
}

pub(crate) proof fn lemma_born_all(f1: Seq<Act>, log: Seq<TlsCall>)
    requires
        mild_from(f1, Seq::<Act>::empty().len() as int),
    ensures
        mild_acts(f1),
{
    assert forall|v: int| 0 <= v < f1.len() implies mild(#[trigger] f1[v]) by {
        assert(mild_from(f1, 0));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_born_prefix(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, f1: Seq<Act>, j: int, e: int)
    requires
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        f1.is_prefix_of(ls[j].acts),
        tls(h, cfg, ls[j], f1).2 is Some,
    ensures
        agree(f1, ls[j].acts.drop_last()),
        0 <= e <= f1.len(),
        ls[j].acts.drop_last().take(e).is_prefix_of(f1),
{
    let l = ls[j];
    let a = l.acts.drop_last();
    assert(agree(f1, a)) by {
        reveal(agree);
        assert forall|v: int| 0 <= v < f1.len() && v < a.len() implies a[v] == #[trigger] f1[v] by {
            assert(f1[v] == l.acts[v]);
        }
        assert forall|v: int| 0 <= v < f1.len() && (#[trigger] f1[v]) is Opened implies v < a.len() by {
            assert(f1[v] == l.acts[v]);
        }
    }
    lemma_failed_there(h, cfg, l, f1, e);
    assert(a.take(e) =~= f1.take(e)) by {
        assert forall|v: int| 0 <= v < e implies a[v] == f1[v] by {
            assert(f1[v] == l.acts[v]);
        }
    }
}

/// The life that a first datagram made: its log's acts, and what HTTP/3 said.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_born_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int,
    d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>) -> (res: (Seq<Act>, int, int))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        accepted_ok(d, 0, now, r, tp, Some(run[m + 1].slots[c].q), ev),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
    ensures
        ({
            let (ss, at, rd) = res;
            let q = run[m + 1].slots[c].q;
            &&& led_of(run, units, m + 1).0.ls[j].acts == Seq::<Act>::empty() + (log_acts(q.log, 1, q.log.len() as int, at, rd, 0) + ss)
            &&& forall|v: int| 0 <= v < ss.len() ==> !((#[trigger] ss[v]) is Opened)
            &&& 1 <= q.log.len()
            &&& !(q.log[0] is Got)
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[m], run[m + 1]);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let q = new.slots[c].q;
    lemma_went_on(h, cfg, run, units, m);
    lemma_unit_of(h, cfg, run, units, m);
    assert(acts_as(w1, acts_next(old, units[m], new, w))) by {
        reveal(crate::slept::went_on);
    }
    let ss = lemma_born_acts(old, units[m], new, w, w1, c);
    lemma_born_first(d, now, r, tp, q, ev);
    assert(w1.ls[j].acts =~= Seq::<Act>::empty() + (log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0) + ss));
    assert forall|v: int| 0 <= v < ss.len() implies !((#[trigger] ss[v]) is Opened) by {
        assert(is_said(ss[v]));
    }
    (ss, old.hist.len() as int, draw_ix(old.hist))
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_born_first(d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
    ensures
        1 <= q.log.len(),
        !(q.log[0] is Got),
{
    crate::heard_step::lemma_accept_rx(d, 0, now, r, tp, q, ev);
    reveal(quictls::api_spec::qs_heard::born_by);
    reveal(quictls::api_spec::qs_heard::log_by);
    reveal(quictls::api_spec::qs_held::log_ext);
    let od = quictls::cids::initial_od(d)->Some_0;
    let b = seq![TlsCall::Born { odcid: od }];
    assert(q.log.take(1)[0] == b[0]);
}

/// The slot that unit `m`, a first datagram, made, and the call that accepted it.
#[verifier::spinoff_prover]
proof fn lemma_newborn_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId) -> (r: (
    Seq<u8>,
    u64,
    SpecRand,
    quic::tp::TransportParams,
    Seq<AppEvent>,
))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
    ensures
        accepted_ok(r.0, 0, r.1, r.2, r.3, Some(run[m + 1].slots[c].q), r.4),
        r.1 == run[m].last_now,
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
        run[m + 1].cfg.chains == cfg.chains,
        run[m + 1].slots[c].addrs.contains_key(0),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
{
    hide(server_ok_run);
    let (old, new) = (run[m], run[m + 1]);
    lemma_unit_of(h, cfg, run, units, m);
    lemma_born_is(old, units[m], new, led_of(run, units, m).0, c);
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, units[m], new, c);
    assert(now == old.last_now);
    assert(new.cfg.chains == cfg.chains) by {
        lemma_cfg_upto(h, cfg, run, units, m + 1);
    }
    assert(new.slots[c].addrs.contains_key(0));
    assert(crate::slot_paths::slot_on_paths(new.slots[c])) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    (d, now, r, tp, ev)
}

/// The probe timeout of a connection that its first datagram opened and ended, by what TLS had read.
#[verifier::spinoff_prover]
proof fn lemma_newborn_pto(cs: Seq<SpecCertChain>, ltp: Seq<u8>, s: SpecSlot, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, 0, now, r, tp, Some(s.q), ev),
        !(s.q.h3s.conn.v_phase_spec() is Open),
        quictls::qsg::born_rtt::quiet_log(s.q.log),
        crate::slot_paths::slot_on_paths(s),
        s.addrs.contains_key(0),
        ran_ok(s.q.log, s.q.tls),
        s.q.tls.cfg == cs && s.q.tls.tp == ltp,
    ensures
        s.q.h3s.conn.v_pto_spec() >= rtt_base(rtt_init(), floor_mad(tls_fold(cs, ltp, s.q.log).1), PacketKind::OneRtt),
{
    quictls::qsg::born_rtt::lemma_born_rtt(d, 0, now, r, tp, s.q, ev);
    assert(quictls::api_spec::qs_view::peer_told(s.q.h3s.conn, s.q.tls)) by {
        reveal(accepted_ok);
    }
    lemma_goes_by(s.q);
    lemma_answers(cs, ltp, s.q);
    lemma_slot_zero();
    lemma_floor(s, tls_fold(cs, ltp, s.q.log).1, rtt_init());
}

/// A connection that its first datagram, unit `m`, opened and ended.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_newborn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        mild_acts(ls[j].acts),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt_init(), floor_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let (d, now, r, tp, ev) = lemma_newborn_slot(h, cfg, run, units, m, c);
    lemma_after_call(h, cfg, run, units, ls, m + 1, c, j);
    lemma_newborn_pto(cfg.chains, ls[j].tp, run[m + 1].slots[c], d, now, r, tp, ev);
    lemma_born_end(h, cfg, run, units, m, c, d, now, r, tp, ev);
}

/// The probe timeout of the connection unit `m` made is at or above the floor its life's TLS facts give (split off `lemma_newborn_tls` for the
/// rlimit).
/// A connection that its first datagram, unit `m`, opened and in which TLS failed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_newborn_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        quiet_end(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        // (no act forgets a path: the server does none)
        no_drop(whole_of(run, units, m + 1)[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) <= 25_000,
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], whole_of(run, units, m + 1)[j].take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].last_now == run[m].last_now,
        !(units[m] is Timer),
{
    hide(server_ok_run);
    let (old, new) = (run[m], run[m + 1]);
    let q = new.slots[c].q;
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    assert(f1.is_prefix_of(l.acts) && tls(h, cfg, l, f1) == tls_fold(cfg.chains, l.tp, q.log) && q.tls.cfg == cfg.chains && q.tls.tp == l.tp && ran_ok(q.log, q.tls)
        && time_of(h, f1) == new.last_now) by {
        reveal(viewed_tls);
    }
    lemma_unit_of(h, cfg, run, units, m);
    lemma_born_is(old, units[m], new, led_of(run, units, m).0, c);
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, units[m], new, c);
    assert(now == old.last_now);
    assert(new.cfg.chains == cfg.chains) by {
        lemma_cfg_upto(h, cfg, run, units, m + 1);
    }
    lemma_born_mild(h, cfg, run, units, ls, m, c, j, e, d, now, r, tp, ev);
    lemma_after_call(h, cfg, run, units, ls, m + 1, c, j);
    quictls::qsg::born_rtt::lemma_born_rtt(d, 0, now, r, tp, q, ev);
    assert(quictls::api_spec::qs_view::peer_told(q.h3s.conn, q.tls)) by {
        reveal(accepted_ok);
    }
    lemma_goes_by(q);
    assert(tls(h, cfg, l, f1).1 == quictls::api_spec::qs_tls::answers(q.log)) by {
        lemma_answers(cfg.chains, l.tp, q);
    }
    let s1 = new.slots[c];
    assert(s1.addrs.contains_key(0));
    assert(crate::slot_paths::slot_on_paths(s1)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    lemma_slot_zero();
    let b = l.acts.drop_last().take(e);
    lemma_mild_init(h, cfg, l, b, f1, x);
    lemma_floor(s1, tls(h, cfg, l, f1).1, rtt(h, cfg, l, b, x));
    assert(f1.take(e) =~= b);
    assert(floor_mad(tls(h, cfg, l, f1).1) == their_mad(tls(h, cfg, l, f1).1));
    assert(s1.q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, l, f1.take(e), x), their_mad(tls(h, cfg, l, f1).1), PacketKind::OneRtt));
    lemma_born_end(h, cfg, run, units, m, c, d, now, r, tp, ev);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_born_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, d: Seq<u8>, now: u64, r: SpecRand,
    tp: quic::tp::TransportParams, ev: Seq<AppEvent>)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        accepted_ok(d, 0, now, r, tp, Some(run[m + 1].slots[c].q), ev),
        now == run[m].last_now,
        run[m + 1].last_now == run[m].last_now,
        run[m + 1].slots[c].q.h3s.conn.rx_log.len() > 0 ==> !quic::rfc_conn::pkt_retires(run[m + 1].slots[c].q.h3s.conn.rx_log.last()),
    ensures
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
{
    let q = run[m + 1].slots[c].q;
    let c0 = quictls::ends::lemma_over_accept(d, 0, now, r, tp, q, ev);
    quictls::ends::lemma_ended_call(c0, q.h3s.conn, now, None, false);
    lemma_over(h, cfg, run, units, m + 1, c);
    reveal(state_told);
    reveal(quictls::ends::ended_in);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// No timer but that of unit `m` could have ended it, and unit `m` is none.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_no_timed_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        !(units[m] is Timer),
    ensures
        !timed_slot(run, units, k, i, c),
{
    hide(server_ok_run);
    if timed_slot(run, units, k, i, c) {
        if k < m {
            assert(stays(run, c, k, i));
            assert(run[m].slots.contains_key(c));
            assert(stays(run, c, k + 1, m)) by {
                assert forall|t: int| k + 1 <= t <= m implies (#[trigger] run[t]).slots.contains_key(c) by {}
            }
            lemma_shut_log(h, cfg, run, units, k + 1, m, c);
            assert(false);
        } else if k > m {
            assert(stays(run, c, m + 1, k));
            lemma_shut_log(h, cfg, run, units, m + 1, k, c);
            assert(false);
        }
        assert(false);
    }
}

/// The period that unit `m` set, as view `i` has it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_kept_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
{
    hide(run_ok);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}

/// Of the whole life of a connection to `x` that a failed handshake ended: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_by_tls(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    let (a, a0) = (l.acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    let at = l.acts.last()->Gone_at;
    assert(at == run[i].hist.len() as int);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let e = choose|e: int| #[trigger] tls_failed_at(h, cfg, l, a, e) && quiet_end(h, cfg, l, a, e);
    assert(stays(run, c, m + 1, i));
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(stays(run, c, i, i));
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_tls_there(h, cfg, run, units, ls, m, i, c, j, x, a, a0, e);
    let f = whole_of(run, units, m + 1)[j];
    lemma_ended_server(h, cfg, run, units, ls, m, i, c, j, x, e);
    lemma_ended_acts(h, cfg, run, units, ts, ls, m, i, c, j, x, e);
}

/// Acts that show the failure hold the first `e` of the life's.
#[verifier::spinoff_prover]
proof fn lemma_failed_prefix(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, e: int)
    requires
        l.acts.len() > 0 && l.acts.last() is Gone,
        f.is_prefix_of(l.acts),
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        tls(h, cfg, l, f).2 is Some,
    ensures
        e <= f.len(),
        l.acts.drop_last().take(e) =~= f.take(e),
{
    lemma_failed_there(h, cfg, l, f, e);
    lemma_same_take(l.acts, f, e);
}

/// Two prefixes agree as far as both go.
proof fn lemma_same_take(a: Seq<Act>, f: Seq<Act>, e: int)
    requires
        f.is_prefix_of(a),
        0 <= e <= f.len(),
        e < a.len(),
    ensures
        a.drop_last().take(e) =~= f.take(e),
{
    assert forall|v: int| 0 <= v < e implies a[v] == f[v] by {
    }
}

/// The acts until the unit hold the first `e` of the life's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_there_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        e <= whole_of(run, units, m + 1)[j].len(),
        ls[j].acts.drop_last().take(e) =~= whole_of(run, units, m + 1)[j].take(e),
{
    lemma_viewed_prefix(h, cfg, run, units, ls, m + 1, c, j);
    lemma_failed_prefix(h, cfg, ls[j], whole_of(run, units, m + 1)[j], e);
}

/// A connection that its first datagram, unit `m`, opened and in which TLS failed: the same.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        quiet_end(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        one_address(h, ls[j], x),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], ls[j].acts.drop_last().take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
{
    hide(server_ok_run);
    lemma_there_prefix(h, cfg, run, units, ls, m, c, j, e);
    assert(whole_of(run, units, m + 1)[j].is_prefix_of(ls[j].acts)) by {
        lemma_viewed_prefix(h, cfg, run, units, ls, m + 1, c, j);
    }
    assert(no_drop(whole_of(run, units, m + 1)[j])) by {
        lemma_whole_home(h, ls[j], whole_of(run, units, m + 1)[j], x);
        lemma_home_no_drop(h, whole_of(run, units, m + 1)[j], x);
    }
    lemma_born_mad(h, cfg, run, units, ls, m, c, j, e);
    lemma_newborn_tls(h, cfg, run, units, ls, m, c, j, x, e);
}

/// The view's acts are the first of the life's.
pub(crate) proof fn lemma_viewed_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        viewed_tls(h, cfg, run, units, ls, k, c, j),
    ensures
        whole_of(run, units, k)[j].is_prefix_of(ls[j].acts),
{
    reveal(viewed_tls);
}

/// The server's side of that end: its probe timeout, and its period.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_server(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        quiet_end(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        one_address(h, ls[j], x),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
    ensures
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], ls[j].acts.drop_last().take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
{
    hide(server_ok_run);
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, c, m, i);
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_who_back(h, cfg, run, units, m, m + 1, c);
        lemma_there(h, cfg, run, units, ls, m, c, j, x, e);
        assert(ls[j].acts.drop_last().take(e) =~= whole_of(run, units, m + 1)[j].take(e)) by {
            lemma_there_prefix(h, cfg, run, units, ls, m, c, j, e);
        }
    } else {
        lemma_ended_born(h, cfg, run, units, ls, m, c, j, x, e);
    }
}

/// ... and what the acts say of the time it took.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        one_address(h, ls[j], x),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        !was_reset(ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& q.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], ls[j].acts.drop_last().take(e), x), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let l = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec() as int;
    lemma_ended_time(h, cfg, run, units, ts, ls, m, i, c, j, x);
    assert(f.len() <= l.acts.len() && f =~= l.acts.take(f.len() as int));
    lemma_ended_home(h, cfg, l, e, f, x, run[m].last_now as int, pto);
}

/// The server's period is over by the time the acts had taken when the slot was gone.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        one_clock(h),
        !was_reset(ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
    ensures
        run[m].last_now + 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() <= time_of(h, ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    reveal(crate::gone_lift::lift_from);
    assert(ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts);
    assert(!moved_about(h, ts[j]));
    lemma_ended_time_any(h, cfg, run, units, ts, ls, m, i, c, j);
}

/// ... whatever addresses the client used, of a close that no clock read found held back where it moved.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_time_any(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int,
    c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        ls[j].acts.len() > 0 && ls[j].acts.last() == (Act::Gone { at: run[i].hist.len() as int }),
        strip(ls[j].acts) == strip(ts[j].acts) && strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        moved_about(h, ts[j]) ==> !held_in(run, units, m + 1, i, c),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        one_clock(h),
        !was_reset(ls[j].acts.drop_last()),
        !asked_ever(h, ls[j].acts.drop_last()),
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
    ensures
        run[m].last_now + 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() <= time_of(h, ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let l = ls[j];
    let (a, a0) = (l.acts.drop_last(), led_of(run, units, i).0.ls[j].acts);
    let at = l.acts.last()->Gone_at;
    assert(at == run[i].hist.len() as int);
    crate::gone_lift::lemma_why_blind(h, a0, a, at);
    crate::gone_lift::lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, l.acts);
    // The period that unit set is over at view `i`: its closed connection has no other reason.
    lemma_kept_till(h, cfg, run, units, m, i, c);
    crate::gone_lift::lemma_why_told(h, cfg, run, units, ts, m, i, c, a0);
    assert forall|k: int| !#[trigger] timed_slot(run, units, k, i, c) by {
        lemma_no_timed_slot(h, cfg, run, units, m, i, k, c);
    }
    assert(end_of(run, m, c) <= run[i].last_now);
}

/// The acts of that life: TLS failed at `e`, no later than `f`, whose time is `t0`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: int, f: Seq<Act>, x: Addr, t0: int, pto: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 0,
        f.len() <= l.acts.len() && f == l.acts.take(f.len() as int),
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        tls(h, cfg, l, f).2 is Some,
        time_of(h, f) <= t0,
        pto >= rtt_base(rtt(h, cfg, l, l.acts.drop_last().take(e), x), their_mad(tls(h, cfg, l, f).1), PacketKind::OneRtt),
        t0 + 3 * pto <= time_of(h, l.acts.drop_last()),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    assert(e <= f.len()) by {
        if f.len() < e {
            assert(f =~= a.take(f.len() as int));
            lemma_failed_ends(h, cfg, l, f);
        }
    }
    assert(a.take(e) =~= l.acts.take(e) && f =~= l.acts.take(f.len() as int));
    crate::gone_idle::lemma_time_on(h, l, e, f.len() as int);
    assert(homebody(h, a, x) && (a[0] is Opened || a[0] is Refused)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < a.len() implies home_act(h, #[trigger] a[v], x) by {
            assert(a[v] == l.acts[v]);
        }
        assert(a[0] == l.acts[0]);
    }
    assert(tls(h, cfg, l, f) == tls(h, cfg, l, a.take(e))) by {
        assert(f.take(e) =~= a.take(e));
        lemma_stopped(h, cfg, l, f, e);
    }
    assert(current_path(h, cfg, l, a.take(e)) == x) by {
        let b = a.take(e);
        assert(homebody(h, b, x)) by {
            lemma_home_take(h, b, a, x);
        }
        assert(b[0] == a[0]);
        lemma_home_path(h, cfg, l, b, x);
    }
    lemma_tls_over(h, cfg, l, a, e, x, t0, pto);
}

/// TLS had failed by the view after unit `m`: the acts until then hold the first `e`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tls_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr,
    a: Seq<Act>, a0: Seq<Act>, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        a == ls[j].acts.drop_last(),
        a0 == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(a0),
        starts(a) && starts(a0),
        tls_failed_at(h, cfg, ls[j], a, e),
    ensures
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) == their_mad(tls(h, cfg, ls[j], a.take(e)).1),
{
    hide(server_ok_run);
    reveal(viewed_tls);
    let l = ls[j];
    assert(run[m + 1].slots.contains_key(c));
    lemma_viewed(h, cfg, run, units, ls, i, c, j, x);
    lemma_viewed(h, cfg, run, units, ls, m + 1, c, j, x);
    lemma_shut_log(h, cfg, run, units, m + 1, i, c);
    let (fi, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, l, l, fi);
    assert(tls(h, cfg, l, a) == tls(h, cfg, l, fi));
    lemma_stopped(h, cfg, l, a, e);
    assert(tls(h, cfg, l, f) == tls(h, cfg, l, fi));
}

// =====================================================================================================================
// Whatever addresses the client used
// =====================================================================================================================

/// `strip` keeps what forgets a path.
pub(crate) proof fn lemma_no_drop_strip(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        no_drop(b),
    ensures
        no_drop(a),
{
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
        if a[i] is Dropped {
            let v = lemma_strip_has(a, i);
            let k = lemma_strip_from(b, v);
            assert(b[k] is Dropped);
        }
    }
}

proof fn lemma_no_drop_prefix(f: Seq<Act>, a: Seq<Act>)
    requires
        f.is_prefix_of(a),
        a.len() > 0 && a.last() is Gone,
        no_drop(a.drop_last()),
    ensures
        no_drop(f),
{
    assert forall|k: int| 0 <= k < f.len() implies !((#[trigger] f[k]) is Dropped) by {
        assert(f[k] == a[k]);
        if k < a.len() - 1 {
            assert(a.drop_last()[k] == a[k]);
        }
    }
}

/// `lemma_ended_server` of a client that moved: the server's probe timeout is that of the path the acts are on when TLS fails.
#[verifier::spinoff_prover]
proof fn lemma_moved_server(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        mild_acts(ls[j].acts.drop_last()) || mild_last(h, ls[j].acts.drop_last(), e),
        no_drop(ls[j].acts.drop_last()),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        rtts_told(h, cfg, ls, run, units),
        tls_new_road(h, cfg, ls, run, units),
    ensures
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            let b = ls[j].acts.drop_last().take(e);
            &&& q.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], b, current_path(h, cfg, ls[j], b)), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
{
    hide(server_ok_run);
    let l = ls[j];
    let f1 = whole_of(run, units, m + 1)[j];
    lemma_there_prefix(h, cfg, run, units, ls, m, c, j, e);
    assert(f1.is_prefix_of(l.acts)) by {
        lemma_viewed_prefix(h, cfg, run, units, ls, m + 1, c, j);
    }
    lemma_no_drop_prefix(f1, l.acts);
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, c, m, i);
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_who_back(h, cfg, run, units, m, m + 1, c);
        assert(open_one(run, units, m, c));
        assert(rtts_at(h, cfg, ls, run, units, m, c)) by {
            reveal(rtts_told);
        }
        lemma_moved_there(h, cfg, run, units, ls, m, c, j, e);
        assert(run[m].slots[c].addrs.contains_value(current_path(h, cfg, l, f1.take(e))) || mild_acts(l.acts.drop_last()) || run[m + 1].slots[c].q.h3s.conn.v_pto_spec()
            >= rtt_base(rtt(h, cfg, l, f1.take(e), current_path(h, cfg, l, f1.take(e))), their_mad(tls(h, cfg, l, f1).1), PacketKind::OneRtt)) by {
            reveal(tls_new_road);
        }
    } else {
        let x = current_path(h, cfg, l, f1.take(e));
        lemma_born_mad(h, cfg, run, units, ls, m, c, j, e);
        lemma_newborn_tls(h, cfg, run, units, ls, m, c, j, x, e);
    }
}

/// `lemma_ended_home` of a client that moved.
#[verifier::spinoff_prover]
proof fn lemma_moved_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: int, f: Seq<Act>, t0: int, pto: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        l.acts.len() > 0,
        f.len() <= l.acts.len() && f == l.acts.take(f.len() as int),
        tls_failed_at(h, cfg, l, l.acts.drop_last(), e),
        tls(h, cfg, l, f).2 is Some,
        time_of(h, f) <= t0,
        ({
            let b = l.acts.drop_last().take(e);
            pto >= rtt_base(rtt(h, cfg, l, b, current_path(h, cfg, l, b)), their_mad(tls(h, cfg, l, f).1), PacketKind::OneRtt)
        }),
        t0 + 3 * pto <= time_of(h, l.acts.drop_last()),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    assert(e <= f.len()) by {
        if f.len() < e {
            assert(f =~= a.take(f.len() as int));
            lemma_failed_ends(h, cfg, l, f);
        }
    }
    assert(a.take(e) =~= l.acts.take(e) && f =~= l.acts.take(f.len() as int));
    crate::gone_idle::lemma_time_on(h, l, e, f.len() as int);
    assert(tls(h, cfg, l, f) == tls(h, cfg, l, a.take(e))) by {
        assert(f.take(e) =~= a.take(e));
        lemma_stopped(h, cfg, l, f, e);
    }
    lemma_tls_over(h, cfg, l, a, e, current_path(h, cfg, l, a.take(e)), t0, pto);
}

/// Two lives that are one once stripped are so without the `Gone` that ends both.
proof fn lemma_strip_but_gone(z: Seq<Act>, l: Seq<Act>)
    requires
        strip(z) == strip(l),
        starts(z) && starts(l),
        z.len() > 0 && z.last() is Gone,
        l.len() > 0 && l.last() is Gone,
    ensures
        strip(z.drop_last()) == strip(l.drop_last()),
        starts(z.drop_last()) && starts(l.drop_last()),
{
    assert(!is_rec(z.last()) && !is_rec(l.last()));
    assert(strip(z) == strip(z.drop_last()).push(blank(z.last())));
    assert(strip(l) == strip(l.drop_last()).push(blank(l.last())));
    assert(strip(z).drop_last() =~= strip(z.drop_last()));
    assert(strip(l).drop_last() =~= strip(l.drop_last()));
}

/// What the server knows at the unit that ended it, where TLS failed.
#[verifier::spinoff_prover]
proof fn lemma_moved_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        strip(ls[j].acts.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
        starts(ls[j].acts.drop_last()) && starts(led_of(run, units, i).0.ls[j].acts),
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        mild_acts(ls[j].acts.drop_last()) || mild_last(h, ls[j].acts.drop_last(), e),
        rtts_told(h, cfg, ls, run, units),
        tls_new_road(h, cfg, ls, run, units),
    ensures
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) == their_mad(tls(h, cfg, ls[j], ls[j].acts.drop_last().take(e)).1),
        ({
            let q = run[m + 1].slots[c].q.h3s.conn;
            let b = ls[j].acts.drop_last().take(e);
            &&& q.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], b, current_path(h, cfg, ls[j], b)), their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1),
                PacketKind::OneRtt)
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
        !(units[m] is Timer),
        run[m + 1].last_now == run[m].last_now,
{
    hide(server_ok_run);
    let a = ls[j].acts.drop_last();
    let a0 = led_of(run, units, i).0.ls[j].acts;
    lemma_tls_there(h, cfg, run, units, ls, m, i, c, j, arbitrary(), a, a0, e);
    assert(no_drop(a)) by {
        crate::heard_out::lemma_none_dropped(h, cfg, run, units, i, c);
        lemma_no_drop_strip(a, a0);
    }
    lemma_moved_server(h, cfg, run, units, ls, m, i, c, j, e);
}

/// ... and three of those timeouts passed before the life was let go.
#[verifier::spinoff_prover]
proof fn lemma_moved_done(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, e: int)
    requires
        0 <= m < units.len(),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0,
        tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e),
        viewed_tls(h, cfg, run, units, ls, m + 1, c, j),
        tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).2 is Some,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m + 1)[j]).1) == their_mad(tls(h, cfg, ls[j], ls[j].acts.drop_last().take(e)).1),
        ({
            let b = ls[j].acts.drop_last().take(e);
            run[m + 1].slots[c].q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, ls[j], b, current_path(h, cfg, ls[j], b)), their_mad(tls(h, cfg, ls[j],
                whole_of(run, units, m + 1)[j]).1), PacketKind::OneRtt)
        }),
        run[m + 1].last_now == run[m].last_now,
        run[m].last_now + 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec() <= time_of(h, ls[j].acts.drop_last()),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let z = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec() as int;
    assert(f.is_prefix_of(z.acts) && time_of(h, f) == run[m + 1].last_now) by {
        reveal(viewed_tls);
    }
    assert(f =~= z.acts.take(f.len() as int));
    lemma_moved_home(h, cfg, z, e, f, run[m].last_now as int, pto);
}

/// A handshake that failed ended the connection, whatever addresses the client used: it was kept for three of its probe timeouts
/// (`master::gone_ok`). Asks the round trips of the views (`rtts_told`), the road (`tls_new_road`) and that no close was held back where the
/// client had moved.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len() && j < ls.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_by_tls(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        // TLS failed where the packets of the failing call leave the round trip readable (of the moved, `lone_last` is not proved: carryover cl-gonemoved-tls-road)
        exists|e: int| #[trigger] tls_failed_at(h, cfg, ls[j], ls[j].acts.drop_last(), e) && (mild_acts(ls[j].acts.drop_last()) || mild_last(h, ls[j].acts.drop_last(), e)),
        rtts_told(h, cfg, ls, run, units),
        tls_new_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::blind_gone::lemma_rest_last(l, z);
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    assert(l.acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
    assert(strip(z.acts) == strip(l.acts) && starts(l.acts) && starts(z.acts)) by {
        reveal(same_life);
    }
    let a = z.acts.drop_last();
    let a0 = led_of(run, units, i).0.ls[j].acts;
    assert(z.acts.last() == (Act::Gone { at: run[i].hist.len() as int }));
    lemma_strip_but_gone(z.acts, l.acts);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let e = choose|e: int| #[trigger] tls_failed_at(h, cfg, z, a, e) && (mild_acts(a) || mild_last(h, a, e));
    assert(stays(run, c, m + 1, i));
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(stays(run, c, i, i));
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_moved_at(h, cfg, run, units, ls, m, i, c, j, e);
    assert(!held_in(run, units, m + 1, i, c) || !moved_about(h, l)) by {
        if moved_about(h, l) {
            crate::gone_paths::lemma_unheld(h, cfg, run, units, m + 1, i, c, j);
        }
    }
    lemma_ended_time_any(h, cfg, run, units, ts, ls, m, i, c, j);
    lemma_moved_done(h, cfg, run, units, ls, m, c, j, e);
}

} // verus!
