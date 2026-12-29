//! What a life sends once the client ended the connection (`master::sent_allowed`; RFC 9000 §10.2.2, §10.3.1): nothing after its Stateless
//! Reset, and nothing but closes after its CONNECTION_CLOSE. quic processes no packet of a connection that is not open, and polls nothing
//! of one that drains; that a life with a `Reset` act is of a connection that drains is by induction over the run (`resets_drain`).
//! docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::came::*;
use crate::client_reset::*;
use crate::credit::{bare, lemma_in_log};
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recovered::chain_of;
use crate::sent_ids::*;
use crate::stand::*;
use crate::strip::*;
use crate::theorem::*;
use crate::why_run::{all_led, led_ok};
use crate::wrote::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::conn::only_close;
use quic::datagram::*;
use quic::frame::SpecFrame;
use quic::lifecycle::Phase;
use quic::rfc_conn::{conn_lawful, none_closes, pkt_closes, rx_of};
use quic::route::ConnId;
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::unbroken;
use quictls::closing::lemma_close_kept;
use quictls::polled::*;
use quictls::qsg::recs::last_dgram;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// `ps`, sent after the acts `a`: the client had not reset the connection, and if it had closed it, they only close.
#[verifier::opaque]
pub open spec fn dgram_shut(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    &&& !was_reset(a)
    &&& last_close(frames_in(h, a)) is Some ==> only_closes(ps)
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_shut(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_shut(h, l.acts.take(n), ps))
}

// =====================================================================================================================
// The client's reset
// =====================================================================================================================

/// The connection drains, or is over: it sends nothing any more.
pub open spec fn no_more(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Draining || q.h3s.conn.v_phase_spec() is Closed
}

/// So of each that the client reset.
#[verifier::opaque]
pub open spec fn resets_drain(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && was_reset(w.ls[w.who[c]].acts) ==> no_more(s.slots[c].q)
}

#[verifier::spinoff_prover]
proof fn lemma_drained_unit(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        world_ok(old, r.0) && world_ok(new, led_next(old, u, new, p, r).0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        who_kept(r.0, led_next(old, u, new, p, r).0),
        unit_ok(old, u, new),
        resets_drain(old, r.0),
        crate::closes::close_kept(old, new, c),
        led_next(old, u, new, p, r).0.who.contains_key(c),
        was_reset(led_next(old, u, new, p, r).0.ls[led_next(old, u, new, p, r).0.who[c]].acts),
    ensures
        no_more(new.slots[c].q),
{
    hide(unit_ok);
    let (w, w2, z) = (r.0, led_next(old, u, new, p, r).0, acts_next(old, u, new, r.0));
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && forall|j: int| 0 <= j < z.ls.len() ==> (#[trigger] z.ls[j]).acts == w2.ls[j].acts) by {
        reveal(led_next);
    }
    let j = w2.who[c];
    let b = w2.ls[j].acts;
    assert(z.ls[j].acts == b);
    assert(w2.who.dom().contains(c));
    let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Reset;
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        assert(w.who.contains_key(c) && w.who[c] == j);
        assert(w.who.dom().contains(c));
        assert(life_grows(w.ls[j], w2.ls[j]));
        assert(b.take(w.ls[j].acts.len() as int)[i] == w.ls[j].acts[i]);
        assert(no_more(old.slots[c].q)) by {
            reveal(resets_drain);
            assert(was_reset(w.ls[j].acts));
        }
    } else {
        let d = lemma_added_reset(old, u, new, w, j, i);
        crate::h3_told::lemma_moved(old, u, new, w);
        assert(w2.who.contains_key(d) && w2.who[d] == j) by {
            assert(moved_next(old, u, new, w).who == z.who) by {
                reveal(acts_next);
            }
        }
        assert(d == c);
    }
}

proof fn lemma_run_close_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        crate::closes::close_kept(run[i], run[i + 1], c),
{
    reveal(crate::closes::closes_ok);
}

#[verifier::spinoff_prover]
proof fn lemma_drained_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        resets_drain(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        reveal(resets_drain);
    } else {
        let i = k - 1;
        lemma_drained_upto(h, cfg, run, units, i);
        lemma_led_step(h, cfg, run, units, i);
        lemma_led_recs(h, cfg, run, units, i);
        let (r, r2) = (led_of(run, units, i), led_of(run, units, k));
        assert(r2 == led_next(run[i], units[i], run[i + 1], place_of(run, units, i), r));
        assert forall|c: ConnId| #[trigger] r2.0.who.contains_key(c) && was_reset(r2.0.ls[r2.0.who[c]].acts) implies no_more(run[k].slots[c].q) by {
            lemma_run_close_kept(h, cfg, run, units, i, c);
            lemma_drained_unit(run[i], units[i], run[i + 1], place_of(run, units, i), r, c);
        }
        reveal(resets_drain);
    }
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

/// What the connection was when it gave the datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_shut(o: SpecQuicServer, now: u64, q: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(o, now, q, Some(p), out),
    ensures
        !no_more(o),
        o.h3s.conn.v_phase_spec() is Open || only_close(last_dgram(q)),
{
    hide(conn_step_close);
    let c = lemma_step_poll(o, now, q, p, out);
    lemma_gave_shut(c, q.h3s.conn, now, last_dgram(q));
    reveal(poll_from);
}

#[verifier::spinoff_prover]
proof fn lemma_gave_shut(o: SpecConn, v: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        poll_gave(o, v, now, d),
    ensures
        o.v_phase_spec() is Open || o.v_phase_spec() is Closing && only_close(d),
{
    hide(quic::api_spec::conn_vocab::v_transmit_ok);
    hide(only_close);
    reveal(poll_gave);
}

/// The client's close, by the acts, is in a packet processed.
#[verifier::spinoff_prover]
proof fn lemma_close_heard(fs: Seq<Fr>, l: Seq<RxPkt>)
    requires
        last_close(fs) is Some,
        bare(fs) == quic::rfc_conn::frames_of(rx_of(l)),
    ensures
        !none_closes(l),
{
    let i = lemma_close_there(fs);
    let g = quic::rfc_conn::frames_of(rx_of(l));
    assert(bare(fs)[i] == fs[i].f);
    lemma_rx_where(l, i);
}

proof fn lemma_close_there(fs: Seq<Fr>) -> (i: int)
    requires
        last_close(fs) is Some,
    ensures
        0 <= i < fs.len(),
        fs[i].f is ConnectionClose,
    decreases fs.len(),
{
    if fs.last().f is ConnectionClose {
        fs.len() - 1
    } else {
        lemma_close_there(fs.drop_last())
    }
}

proof fn lemma_rx_where(l: Seq<RxPkt>, i: int)
    requires
        0 <= i < quic::rfc_conn::frames_of(rx_of(l)).len(),
        quic::rfc_conn::frames_of(rx_of(l))[i] is ConnectionClose,
    ensures
        !none_closes(l),
    decreases l.len(),
{
    if l.len() > 0 {
        let b = l.drop_last();
        let m = rx_of(b).len();
        let x = l.last();
        assert(rx_of(l) == rx_of(b) + quic::rfc_conn::pkt_frames(x));
        if i < m {
            assert(quic::rfc_conn::frames_of(rx_of(b))[i] == quic::rfc_conn::frames_of(rx_of(l))[i]);
            lemma_rx_where(b, i);
            let k = choose|k: int| 0 <= k < b.len() && pkt_closes(#[trigger] b[k]);
            assert(l[k] == b[k]);
        } else {
            assert(x.p.frames[i - m] is ConnectionClose);
            assert(pkt_closes(l[l.len() - 1]));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: SpecSlot, o: SpecQuicServer, q: SpecQuicServer, p: PathId)
    requires
        stood(h, cfg, l, n, s, o, q, p),
        l.acts[n] is Sent,
        0 <= n < l.acts.len(),
        conn_lawful(o.h3s.conn),
        rx_pkts(o.h3s.conn) == quictls::api_spec::qs_acts::got_pkts(o.log),
        was_reset(l.acts.take(n)) ==> no_more(o),
    ensures
        dgram_shut(h, l.acts.take(n), l.acts[n]->Sent_ps),
{
    let (a, at, ps) = (l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    let l0 = Life { acts: a, ..l };
    reveal(stood);
    lemma_poll_shut(o, ev_now(h[at]), q, p, ev_data(h[at]));
    let v = o.h3s.conn;
    if last_close(frames_in(h, a)) is Some {
        lemma_in_log(h, cfg.chains, l0, o.log);
        lemma_rx_frames(v.rx_log);
        lemma_close_heard(frames_in(h, a), v.rx_log);
        if v.v_phase_spec() is Open {
            quic::rfc_conn::lemma_open_unclosed(v);
        }
    }
    reveal(dgram_shut);
}

// =====================================================================================================================
// In the run
// =====================================================================================================================

/// The states a transmit unit passes: each as the first, no nearer to open.
proof fn lemma_chain_shut(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        led_ok_at(old.slots[c].q),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        led_ok_at(chain[i]),
        no_more(old.slots[c].q) ==> no_more(chain[i]),
    decreases i,
{
    if i > 0 {
        let k = i - 1;
        lemma_chain_shut(old, c, now, new, chain, paths, k);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k));
        assert(transmit_step(chain[k], now, chain[i], Some(paths[k]), ev_data(new.hist[old.hist.len() + k])));
        lemma_close_kept(chain[k], chain[i]);
        assert(quictls::why_known::one_call(chain[k], chain[i]));
        quictls::why_known::lemma_known_step(chain[k], chain[i]);
        quictls::pkts_run::lemma_pkts_step(chain[k], chain[i]);
        quictls::unbroken::lemma_unbroken_step(chain[k], chain[i]);
    }
}

/// What `led_ok` has of a connection alone.
pub open spec fn led_ok_at(q: SpecQuicServer) -> bool {
    quictls::why_known::why_told(q) && quictls::api_spec::qs_link::pkts_told(q) && unbroken(q)
}

#[verifier::spinoff_prover]
proof fn lemma_shut_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        dgram_shut(h, ls[j].acts.take(n), ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
    reveal(sent_in);
    let (c, now, w) = (units[k]->Transmit_slot, units[k]->Transmit_now, led_of(run, units, k).0);
    assert(unit_ok(run[k], units[k], run[k + 1])) by {
        lemma_led_step(h, cfg, run, units, k);
    }
    let (chain, paths) = lemma_chain_is(run[k], c, now, run[k + 1]);
    assert(led_ok(w.ls[w.who[c]], run[k].slots[c].q)) by {
        crate::why_run::lemma_led_known(h, cfg, run, units, k);
        reveal(all_led);
    }
    lemma_chain_shut(run[k], c, now, run[k + 1], chain, paths, i);
    let (a, xs) = (ls[j].acts.take(n), chain_acts(run[k], c, now, run[k + 1]));
    assert(was_reset(a) ==> no_more(o)) by {
        if was_reset(a) {
            let m = choose|m: int| 0 <= m < a.len() && (#[trigger] a[m]) is Reset;
            if m >= w.ls[j].acts.len() {
                assert(a[m] == xs[m - w.ls[j].acts.len()]);
            } else {
                assert(a[m] == w.ls[j].acts[m]);
            }
            assert(was_reset(w.ls[j].acts));
            lemma_drained_upto(h, cfg, run, units, k);
            reveal(resets_drain);
        }
    }
    assert(rx_pkts(o.h3s.conn) == quictls::api_spec::qs_acts::got_pkts(o.log)) by {
        reveal(quictls::api_spec::qs_link::pkts_told);
    }
    lemma_dgram_shut(h, cfg, ls[j], n, s, o, q, p);
}

/// Of the lives of a run, each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        dgrams_shut(h, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_shut(h, l.acts.take(n), ps)) by {
        if l.acts[n] is Sent {
            lemma_shut_at(h, cfg, run, units, ls, j, n);
        }
    }
    reveal(dgrams_shut);
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_shut(h, l),
    ensures
        dgrams_shut(h, m),
{
    reveal(dgrams_shut);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_shut(h, m.acts.take(i), ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(dgram_shut(h, a, ps));
            lemma_folds(h, cfg, l, m, a, b);
            reveal(dgram_shut);
            if was_reset(b) {
                let x = choose|x: int| 0 <= x < b.len() && (#[trigger] b[x]) is Reset;
                let y = lemma_act_in(b, a, x);
                assert(a[y] is Reset);
            }
        }
    }
}

} // verus!
