//! `master::gone_ok` of a connection whose client moved (row e5-deadlines, docs/areas/cl-recpaths.md): the timer's arm. All `gone_ok`
//! reads of a path is `three_ptos` of the one the connection is on. At the view where the timer runs, the premises are that the table
//! tells every path's round trip (`paths_told`) and that the connection's active path is to where the acts have it (the road).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone_waited::{lemma_deadline_open, lemma_idle_from, lemma_three, lemma_waited_here};
use crate::master::*;
use crate::paths_home::{path_told, paths_told};
use crate::theorem::*;
use quic::api::recovery::rtt_base;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::evict::{path_slot, slots};
use quic::api_spec::p10a::hs_deadline;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// The road: slot `s` has an address for its connection's active path, and it is where the acts `a` have the connection.
pub open spec fn on_the_road(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot) -> bool {
    let p = s.q.h3s.conn.paths.paths.active_spec();
    s.addrs.contains_key(p) && s.addrs[p] == current_path(h, cfg, l, a)
}

/// The probe timeout of a connection that may have several paths: no less than the acts' for the path it is on.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_pto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot)
    requires
        quic::api::conn::conn_inv(s.q.h3s.conn),
        s.q.h3s.conn.v_phase_spec() is Open,
        paths_told(h, cfg, l, a, s.q.h3s.conn.ld.now_state(), s.addrs),
        on_the_road(h, cfg, l, a, s),
    ensures
        s.q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, l, a, current_path(h, cfg, l, a)), s.q.h3s.conn.v_peer_mad_spec(), PacketKind::OneRtt),
{
    let k = s.q.h3s.conn;
    let v = k.ld.now_state().v;
    assert(k.rs == Some(v)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    lemma_unfold_v_pto_spec(k);
    let ps = k.paths.paths;
    let p = ps.active_spec();
    ps.lemma_wf();
    assert(ps.has(p));
    assert(path_told(h, cfg, l, a, k.ld.now_state(), path_slot(p), s.addrs[p]));
    let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == p;
    let ids = slots(ps.ids());
    assert(ids[i] == path_slot(p));
    quic::conn::lemma_pto_max_ge(v, ids, k.v_peer_mad_spec(), i);
}

/// A timer that ran out by the idle timeout or the handshake's deadline: the acts say so too. `times`, `tps` and `complete` are what
/// `slept::times_seen`, `slept::tps_seen` and the handshake's phase tell, none of which a move touches.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, now: u64)
    requires
        quic::api::conn::conn_inv(s.q.h3s.conn),
        s.q.h3s.conn.v_phase_spec() is Open,
        paths_told(h, cfg, l, a, s.q.h3s.conn.ld.now_state(), s.addrs),
        on_the_road(h, cfg, l, a, s),
        crate::slept::times_seen(h, a, s),
        crate::slept::tps_seen(h, cfg, l, a, s.q),
        hs_at(s),
        crate::dropped::slot_sound(s.q),
        time_of(h, a) == now,
        hs_complete(h, cfg, l, a) == (s.q.tls.hs.phase is Complete),
        s.q.h3s.conn.v_deadline_passed(now),
        now < u64::MAX,
    ensures
        waited_at(h, cfg, l, a, a.len() as int),
{
    reveal(crate::slept::tps_seen);
    reveal(crate::slept::times_seen);
    let k = s.q.h3s.conn;
    lemma_deadline_open(k, now);
    lemma_unfold_v_hs_dl_spec(k);
    assert(k.live.complete == (s.q.tls.hs.phase is Complete)) by {
        crate::slept::lemma_sound_told(s.q);
        lemma_unfold_v_live(k, PacketKind::OneRtt);
    }
    lemma_moved_pto_low(h, cfg, l, a, s);
    let (u, y) = (cfg.params@.max_idle_timeout, their_tp(tls(h, cfg, l, a).1).max_idle_timeout);
    let t = if u == 0 { y } else if y == 0 || u < y { u } else { y };
    if t > 0 && now >= k.lc.idle.last + t * 1000 && now >= k.lc.idle.last + 3 * k.v_pto_spec() {
        lemma_idle_from(h, cfg, l, a, current_path(h, cfg, l, a), k.v_pto_spec(), t, now);
    }
    lemma_waited_here(h, cfg, l, a, now);
}

/// An act that is no packet taken and no TLS call leaves TLS where it was ...
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_still_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, y: Act)
    requires
        !(y is Opened) && !(y is Tls),
    ensures
        tls(h, cfg, l, b.push(y)) == tls(h, cfg, l, b),
{
    assert(b.push(y).drop_last() =~= b);
    assert(b.push(y).last() == y);
}

/// ... an act of no open connection's, the time it was last active ...
#[verifier::spinoff_prover]
proof fn lemma_still_active(h: Seq<Ev>, b: Seq<Act>, y: Act)
    requires
        !live_act(y),
    ensures
        last_active(h, b.push(y)) == last_active(h, b),
{
    assert(b.push(y).drop_last() =~= b);
    assert(b.push(y).last() == y);
    if y is Sent {
        let ps = y->Sent_ps;
        assert(only_closes(ps));
        assert forall|i: int| 0 <= i < ps.len() implies !eliciting((#[trigger] ps[i]).frames) by {
            assert forall|f: int| 0 <= f < ps[i].frames.len() implies !quic::payload::ack_eliciting(
                quic::frame::spec_frame_type(#[trigger] ps[i].frames[f])) by {
                assert(ps[i].frames[f] is ConnectionClose);
            }
        }
    }
}

/// ... and one that neither takes a packet nor forgets `x`, the period of the path to `x`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_still_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, y: Act, x: Addr)
    requires
        !(y is Opened) && y != (Act::Dropped { to: x }),
    ensures
        rtt(h, cfg, l, b.push(y), x).smoothed == rtt(h, cfg, l, b, x).smoothed,
        rtt(h, cfg, l, b.push(y), x).var == rtt(h, cfg, l, b, x).var,
{
    if y is Dropped {
        assert(b.push(y).drop_last() =~= b);
        assert(b.push(y).last() == y);
    } else {
        crate::home::lemma_mute_push(h, cfg, l, b, y, x);
    }
}

/// Acts that are none of an open connection's, no TLS call and no forgetting of `x` move neither deadline of the path to `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, n: int, m: int, x: Addr)
    requires
        0 < n <= m <= g.len(),
        forall|v: int| n <= v < g.len() ==> !live_act(#[trigger] g[v]) && !(g[v] is Tls) && g[v] != (Act::Dropped { to: x }),
    ensures
        tls(h, cfg, l, g.take(m)) == tls(h, cfg, l, g.take(n)),
        last_active(h, g.take(m)) == last_active(h, g.take(n)),
        rtt(h, cfg, l, g.take(m), x).smoothed == rtt(h, cfg, l, g.take(n), x).smoothed,
        rtt(h, cfg, l, g.take(m), x).var == rtt(h, cfg, l, g.take(n), x).var,
    decreases m - n,
{
    if n < m {
        lemma_moved_still(h, cfg, l, g, n, m - 1, x);
        let y = g[m - 1];
        assert(g.take(m) =~= g.take(m - 1).push(y));
        assert(!live_act(g[m - 1]));
        lemma_still_tls(h, cfg, l, g.take(m - 1), y);
        lemma_still_active(h, g.take(m - 1), y);
        lemma_still_rtt(h, cfg, l, g.take(m - 1), y, x);
    }
}

/// The deadlines of the path the connection was on, passed after the first `n` acts, have passed after all of them, while it stays on
/// that path.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, n: int)
    requires
        0 < n <= g.len(),
        current_path(h, cfg, l, g) == current_path(h, cfg, l, g.take(n)),
        forall|v: int| n <= v < g.len() ==> !live_act(#[trigger] g[v]) && !(g[v] is Tls) && g[v] != (Act::Dropped { to: current_path(h, cfg, l, g.take(n)) }),
        time_of(h, g.take(n)) <= time_of(h, g),
        waited_at(h, cfg, l, g, n),
    ensures
        gone_ok(h, cfg, l, g),
{
    let f = g.take(n);
    let x = current_path(h, cfg, l, f);
    assert(g.take(g.len() as int) =~= g);
    lemma_moved_still(h, cfg, l, g, n, g.len() as int, x);
    assert(f.take(1) =~= g.take(1));
    lemma_three(h, cfg, l, g, x);
    lemma_three(h, cfg, l, f, x);
    assert(three_ptos(h, cfg, l, g) == three_ptos(h, cfg, l, f));
    assert(kept_for(h, cfg, l, g, false) == three_ptos(h, cfg, l, g));
    assert(hs_complete(h, cfg, l, g) == hs_complete(h, cfg, l, f));
}

} // verus!
