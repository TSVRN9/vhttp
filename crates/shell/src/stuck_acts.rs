//! A state of a transmit that is stuck by the HANDSHAKE_DONE has `done_dropped` on the whole list of acts so far: what `done_stuck` asks,
//! read off the run (docs/areas/cl-echofull.md).
use vstd::prelude::*;
use crate::blind_rest::alike;
use crate::decided::agrees;
use crate::exact::*;
use crate::gens::chain_acts;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::strip::{lemma_blind, lemma_blind_tls, starts, strip};
use crate::tabled::{lemma_life_here, lemma_sent_so_far, lemma_unit_acts};
use crate::tabled_chain::{based, lemma_based_alike, lemma_of_join, lemma_stuck_records, lemma_who_tps, lemma_shape, lemma_one_step};
use crate::theorem::*;
use crate::woven::{whole, whole_of};
use quic::conn::{conn_table_stuck, done_owed};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Datagrams sent give TLS nothing.
pub proof fn lemma_tls_sends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Sent,
    ensures
        tls(h, cfg, l, a + ys) == tls(h, cfg, l, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        lemma_tls_sends(h, cfg, l, a, zs);
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys[ys.len() - 1]);
    }
}

/// A HANDSHAKE_DONE among the frames that the first `n` acts sent went in a 1-RTT packet.
pub proof fn lemma_done_one_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        crate::sent_known::dgrams_known(h, cfg, l),
        0 <= n <= l.acts.len(),
    ensures
        forall|z: int| 0 <= z < frames_out(h, l.acts.take(n)).len() && (#[trigger] frames_out(h, l.acts.take(n))[z]).f is HandshakeDone
            ==> frames_out(h, l.acts.take(n))[z].k is OneRtt,
    decreases n,
{
    if n == 0 {
        assert(l.acts.take(0) =~= Seq::<Act>::empty());
    } else {
        let i = n - 1;
        lemma_done_one_rtt(h, cfg, l, i);
        let (a, b) = (l.acts.take(i), l.acts.take(n));
        assert(b.drop_last() =~= a && b.last() == l.acts[i]);
        let before = frames_out(h, a);
        assert forall|z: int| 0 <= z < frames_out(h, b).len() && (#[trigger] frames_out(h, b)[z]).f is HandshakeDone implies frames_out(h, b)[z].k is OneRtt by {
            if z < before.len() {
                assert(frames_out(h, b)[z] == before[z]);
            } else {
                if let Act::Sent { at, ps, .. } = l.acts[i] {
                    let o = crate::home_short::lemma_frames_from(ev_now(h[at]), ev_peer(h[at]), ps, z - before.len());
                    assert(frames_out(h, b)[z] == frames_of(ev_now(h[at]), ev_peer(h[at]), ps)[z - before.len()]);
                    reveal(crate::sent_known::dgrams_known);
                    reveal(crate::sent_known::dgram_known);
                    assert(crate::sent_known::frame_known(h, cfg, l, a, ps[o.0].kind, ps[o.0].frames[o.1]));
                }
            }
        }
    }
}

/// No send of a transmit grants keys or discards any.
pub proof fn lemma_chain_live(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        chain[m].h3s.conn.v_live(PacketKind::OneRtt) == old.slots[c].q.h3s.conn.v_live(PacketKind::OneRtt),
    decreases m,
{
    lemma_shape(old, c, now, new, chain, paths);
    if m > 0 {
        let y = m - 1;
        let h0 = old.hist.len() as int;
        lemma_chain_live(old, c, now, new, chain, paths, y);
        assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, y));
        lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, y);
        quictls::ends::lemma_transmit_live_same(chain[y], now, chain[y + 1], Some(paths[y]), ev_data(new.hist[h0 + y]));
    }
}

/// What a transmit says of the state it began from and of state `m` of its chain: the connection's invariants, and its recovery's timers
/// read by what TLS had (RFC 9002 §6.2.1).
proof fn lemma_chain_sound(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
    ensures
        quictls::api_spec::qs_gone::timer_told(old.slots[c].q),
        quic::api::conn::conn_inv(chain[m].h3s.conn),
{
    lemma_shape(old, c, now, new, chain, paths);
    let h0 = old.hist.len() as int;
    let k = new.hist.len() - old.hist.len();
    if k > 0 {
        assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, 0));
        lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, 0);
        lemma_step_sound(chain[0], now, chain[1], Some(paths[0]), ev_data(new.hist[h0]));
    } else {
        lemma_step_sound(chain[0], now, chain[1], None, Seq::empty());
    }
    if m > 0 {
        let y = m - 1;
        assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, y));
        lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, y);
        lemma_step_sound(chain[y], now, chain[m], Some(paths[y]), ev_data(new.hist[h0 + y]));
    }
}

proof fn lemma_step_sound(p: SpecQuicServer, now: u64, q: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(p, now, q, r, out),
    ensures
        quictls::api_spec::qs_gone::timer_told(p),
        quic::api::conn::conn_inv(p.h3s.conn),
        quic::api::conn::conn_inv(q.h3s.conn),
{
    reveal(transmit_step);
    reveal(both_kept);
}

/// The whole list so far, but for recovery's, is the plain life's first `b.len()` acts, the datagrams of the unit among them.
spec fn shown(h: Seq<Ev>, l: Life, fs: Seq<Act>, a0: Seq<Act>, ys: Seq<Act>, aa: Seq<Act>) -> bool {
    let b = a0 + ys;
    &&& b.len() <= l.acts.len() && b == l.acts.take(b.len() as int)
    &&& forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Sent
    &&& strip(aa) == strip(b) && starts(aa) && starts(b)
    &&& strip(fs) == strip(a0) && starts(fs) && starts(a0)
}

/// The facts of `shown`, from what the run says of the two lists (no run in this context).
proof fn lemma_shown_from(h: Seq<Ev>, l: Life, fs: Seq<Act>, a0: Seq<Act>, all: Seq<Act>, g: Seq<Act>, lo: int, m: int)
    requires
        0 <= lo <= m <= all.len(),
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]) is Sent,
        (a0 + all).is_prefix_of(l.acts),
        strip(a0 + all.take(lo)) == strip(g),
        starts(a0 + all.take(lo)), starts(g), g.len() > 0, a0.len() > 0,
        strip(fs) == strip(a0), starts(fs), starts(a0),
    ensures
        shown(h, l, fs, a0, all.take(m), g + all.subrange(lo, m)),
{
    let (b, zs) = (a0 + all.take(m), all.subrange(lo, m));
    let aa = g + zs;
    assert(strip(aa) == strip(b) && starts(aa) && starts(b)) by {
        crate::woven::lemma_strip_cat(g, zs);
        crate::woven::lemma_strip_cat(a0 + all.take(lo), zs);
        lemma_of_join(a0, all, lo, m);
        assert(aa[0] == g[0]);
        assert(b[0] == a0[0]);
    }
    let full = l.acts;
    assert(b =~= full.take(b.len() as int) && b.len() <= full.len()) by {
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == full[i] by {
            assert(b[i] == (a0 + all)[i]);
            assert((a0 + all)[i] == full.take((a0 + all).len() as int)[i]);
        }
    }
    assert forall|i: int| 0 <= i < all.take(m).len() implies (#[trigger] all.take(m)[i]) is Sent by {
        assert(all.take(m)[i] == all[i]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let all = chain_acts(run[n], c, now, run[n + 1]);
            &&& 0 <= j < ls.len()
            &&& shown(h, ls[j], whole_of(run, units, n)[j], led_of(run, units, n).0.ls[j].acts, all.take(m), g + all.subrange(lo, m))
            &&& whole(run, units, ls)[j].tp == ls[j].tp
        }),
{
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let all = chain_acts(old, c, now, new);
    lemma_sent_so_far(old, c, now, new, chain, paths, m);
    lemma_life_here(h, cfg, run, units, ls, n, c);
    lemma_life_here(h, cfg, run, units, ls, n + 1, c);
    lemma_based_alike(run, units, ls, n, c, now, chain, g, lo);
    let a0 = w.ls[j].acts;
    assert(led_of(run, units, n + 1).0.ls[j].acts == a0 + all);
    lemma_shown_from(h, ls[j], whole_of(run, units, n)[j], a0, all, g, lo, m);
}

/// TLS is complete by the whole list, where it is by the view's.
#[verifier::spinoff_prover]
proof fn lemma_shown_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life, fs: Seq<Act>, a0: Seq<Act>, ys: Seq<Act>, aa: Seq<Act>)
    requires
        shown(h, l, fs, a0, ys, aa),
        mm.tp == l.tp,
        hs_complete(h, cfg, l, fs),
    ensures
        hs_complete(h, cfg, mm, aa),
{
    let b = a0 + ys;
    lemma_blind_tls(h, cfg, mm, l, aa);
    lemma_blind_tls(h, cfg, l, l, b);
    lemma_tls_sends(h, cfg, l, a0, ys);
    lemma_blind_tls(h, cfg, l, l, a0);
    lemma_blind_tls(h, cfg, l, l, fs);
}

/// The packets sent by the whole list are numbered apart, and a HANDSHAKE_DONE among them went at 1-RTT.
#[verifier::spinoff_prover]
proof fn lemma_shown_packets(h: Seq<Ev>, cfg: SpecConfig, l: Life, fs: Seq<Act>, a0: Seq<Act>, ys: Seq<Act>, aa: Seq<Act>)
    requires
        shown(h, l, fs, a0, ys, aa),
        crate::numbers::all_rise(crate::outs::sents(l.acts)),
        crate::sent_known::dgrams_known(h, cfg, l),
    ensures
        crate::home_ack::apart_all(pkts(h, aa)),
        forall|z: int| 0 <= z < frames_out(h, aa).len() && (#[trigger] frames_out(h, aa)[z]).f is HandshakeDone ==> frames_out(h, aa)[z].k is OneRtt,
{
    let b = a0 + ys;
    lemma_blind(h, aa);
    lemma_blind(h, b);
    crate::numbers::lemma_numbers_rise(h, l);
    crate::home_full::lemma_rise_apart(h, l);
    crate::act_ok::lemma_pkts_prefix(h, l.acts, b.len() as int);
    let (x, y) = (pkts(h, b), pkts(h, l.acts));
    assert forall|i: int, k: int| 0 <= i < k < x.len() implies !((#[trigger] x[i]).k == (#[trigger] x[k]).k && x[i].pn == x[k].pn) by {
        assert(x[i] == y[i] && x[k] == y[k]);
    }
    lemma_done_one_rtt(h, cfg, l, b.len() as int);
    assert(frames_out(h, aa) == frames_out(h, l.acts.take(b.len() as int)));
}

/// The connection was open before the datagrams, where it is open after `m` of them.
proof fn lemma_old_open(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
    ensures
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    lemma_shape(old, c, now, new, chain, paths);
    if !(old.slots[c].q.h3s.conn.v_phase_spec() is Open) {
        crate::tabled::lemma_closed_keeps((false, false), old, c, now, new, chain, paths, 0, m);
    }
}

/// At an open connection's view: TLS is complete by the list where the state says so, and the 1-RTT space is not given up.
#[verifier::spinoff_prover]
proof fn lemma_old_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        led_of(run, units, n).0.who.contains_key(c),
        run[n].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let q = run[n].slots[c].q;
            &&& hs_complete(h, cfg, ls[j], whole_of(run, units, n)[j]) == (q.tls.hs.phase is Complete)
            &&& q.h3s.conn.ld.now_state().v.space_gen[2] == 0
        }),
{
    hide(server_ok_run);
    crate::tabled_chain::lemma_who_tps(h, cfg, run, units, ls, n, c, now);
    crate::home_road::lemma_view_phase_any(h, cfg, ls, run, units, n, c);
}

/// A state of the chain with 1-RTT keys for sending began from a complete handshake.
proof fn lemma_old_complete(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
        chain[m].h3s.conn.live.complete,
    ensures
        old.slots[c].q.tls.hs.phase is Complete,
{
    lemma_old_open(old, c, now, new, chain, paths, m);
    let v = chain[m].h3s.conn;
    lemma_chain_live(old, c, now, new, chain, paths, m);
    lemma_chain_sound(old, c, now, new, chain, paths, m);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
    assert(v.v_live(PacketKind::OneRtt));
    assert(old.slots[c].q.tls.hs.phase is Complete) by {
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
}

/// The connection's invariants have its HANDSHAKE_DONE in recovery's history (`conn_held`).
proof fn lemma_inv_held(v: quic::api_spec::conn_view::SpecConn)
    requires
        quic::api::conn::conn_inv(v),
    ensures
        quic::api_spec::conn_held::held(v),
        v.v_phase_spec() is Open ==> quic::api_spec::ld_once::lone_done(v.ld, v.hs.hs_done),
{
    reveal(quic::api_spec::ld_held::told_held);
}

proof fn lemma_done_held(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
        chain[m].h3s.conn.hs.hs_done is Pending,
    ensures
        quic::api_spec::ld_once::lone_done(chain[m].h3s.conn.ld, quic::conn::HsDone::Pending),
{
    lemma_chain_sound(old, c, now, new, chain, paths, m);
    lemma_inv_held(chain[m].h3s.conn);
}

/// What the state the glue found stuck says: TLS complete by the view's whole list, HANDSHAKE_DONE owed in recovery's own history.
#[verifier::spinoff_prover]
proof fn lemma_stuck_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        led_of(run, units, n).0.who.contains_key(c),
        conn_table_stuck(chain[m].h3s.conn),
        done_owed(chain[m].h3s.conn),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let v = chain[m].h3s.conn;
            &&& hs_complete(h, cfg, ls[j], whole_of(run, units, n)[j])
            &&& run[n].slots[c].q.h3s.conn.ld.now_state().v.space_gen[2] == 0
            &&& v.hs.hs_done is Pending
            &&& quic::api_spec::ld_once::lone_done(v.ld, quic::conn::HsDone::Pending)
        }),
{
    let (old, new) = (run[n], run[n + 1]);
    let v = chain[m].h3s.conn;
    lemma_old_open(old, c, now, new, chain, paths, m);
    lemma_old_told(h, cfg, run, units, ls, n, c, now);
    lemma_old_complete(old, c, now, new, chain, paths, m);
    lemma_done_held(old, c, now, new, chain, paths, m);
}

/// Where the glue finds the table stuck by the HANDSHAKE_DONE, the whole list so far has it dropped.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_dropped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        // the state the close was built from is the last that `g` follows
        lo == m,
        m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
        done_owed(chain[m].h3s.conn),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let aa = g + chain_acts(run[n], c, now, run[n + 1]).subrange(lo, m);
            &&& done_dropped(h, cfg, whole(run, units, ls)[j], aa)
            &&& tracked(h, cfg, whole(run, units, ls)[j], aa) >= quic::api::recovery::MAX_RECORDS
        }),
{
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let j = w.who[c];
    let (l, mm) = (ls[j], whole(run, units, ls)[j]);
    let all = chain_acts(old, c, now, new);
    let aa = g + all.subrange(lo, m);
    let r = chain[m].h3s.conn.ld;
    assert(0 <= m) by {
        reveal(crate::tabled_chain::based_at);
    }
    assert(agrees(aa, r, r.steps.len() as int)) by {
        assert(aa =~= g);
        reveal(crate::tabled_chain::based_at);
    }
    lemma_stuck_records(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m);
    lemma_stuck_state(h, cfg, run, units, ls, n, c, now, chain, paths, m);
    lemma_shown(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m);
    let (fs, a0, ys) = (whole_of(run, units, n)[j], w.ls[j].acts, all.take(m));
    lemma_shown_tls(h, cfg, l, mm, fs, a0, ys, aa);
    assert(crate::numbers::all_rise(crate::outs::sents(l.acts))) by {
        crate::numbers::lemma_rise_upto(h, cfg, run, units, units.len() as int);
        reveal(lives_are);
        reveal(crate::numbers::lives_rise);
    }
    crate::sent_known::lemma_dgrams_known(h, cfg, run, units, ls, j);
    lemma_shown_packets(h, cfg, l, fs, a0, ys, aa);
    // blind to whose life: the whole one's datagrams are the plain one's
    crate::done_stuck::lemma_stuck_done(h, cfg, mm, aa, r, old.slots[c].addrs);
    crate::tabled::lemma_tracked_more(h, cfg, l, mm, aa, aa);
}

} // verus!
