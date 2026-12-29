//! `master::act_ok` of the datagrams from which on a connection to one address only closes (`master::quits`): each finds everything done that the
//! last packet decided (`settled`), or goes with a CONNECTION_CLOSE and nothing of an open connection comes after it, so that `shuts` holds with the
//! reason that `closes_known` has of that close. A connection that no packet ended had its recovery done, for the unit that ended it took nothing in.
//! By induction over the run, of the whole lives. The clock reads are in shut_ticks.rs; what is left is a packet opened behind one more in the
//! datagram that ended the connection, the last of them before it with an ACK frame.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
#[cfg(verus_keep_ghost)]
use crate::settling::all_settled;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
use crate::exact::*;
use crate::decided::decided;
use crate::heard::is_rx;
use crate::home::*;
use crate::home_end::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::acts_as;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::plain::*;
use crate::recs::*;
use crate::ruling::*;
use crate::settling::*;
use crate::shut::lemma_who;
use crate::slept::{lemma_dropped_acts, lemma_stayed_at, lemma_went_on};
use crate::story::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::conn_step::conn_step_poll_transmit;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_compose::h3s_step_transmit;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::resets::quiet;
use quictls::shut::closes_it;

verus! {

// =====================================================================================================================
// What is left
// =====================================================================================================================

/// Before act `n` of `a` the connection took something in, a packet or what one brought, and from there on it only closed: that ended it.
pub open spec fn shut_in(a: Seq<Act>, n: int) -> bool {
    exists|m: int| 0 <= m < n && is_rx(#[trigger] a[m]) && quits(a, m)
}

/// The last packet opened in `a` brought an ACK frame. Without one it decides nothing, and all is done (`lemma_unacked_settled`).
pub open spec fn acked_last(a: Seq<Act>) -> bool {
    exists|m: int| 0 <= m < a.len() && acks(#[trigger] a[m]) && none_from(a, m + 1)
}

pub open spec fn acks(x: Act) -> bool {
    x matches Act::Opened { p, .. } && exists|f: int| 0 <= f < p.frames.len() && (#[trigger] p.frames[f]) is Ack
}

proof fn lemma_unfated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt)
    requires
        !decided(a, x.k, x.pn),
        !acked_last(a),
    ensures
        fated(h, cfg, l, a, x) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let (b, y, n) = (a.drop_last(), a.last(), a.len() - 1);
        assert(!decided(b, x.k, x.pn)) by {
            assert(forall|i: int| 0 <= i < b.len() ==> b[i] == a[i]);
        }
        if y is Opened {
            assert(!acks(y)) by {
                assert(a[n] == y && none_from(a, n + 1));
            }
            lemma_fate_none(h, cfg, l, b, y, y->Opened_p.frames.len() as int, x);
        } else {
            assert(!acked_last(b)) by {
                if acked_last(b) {
                    let m = choose|m: int| 0 <= m < b.len() && acks(#[trigger] b[m]) && none_from(b, m + 1);
                    assert(none_from(a, m + 1)) by {
                        assert forall|v: int| m + 1 <= v < a.len() implies !((#[trigger] a[v]) is Opened) by {
                            if v < n {
                                assert(b[v] == a[v]);
                            }
                        }
                    }
                    assert(acks(a[m]));
                }
            }
            lemma_unfated(h, cfg, l, b, x);
        }
    }
}

/// Nothing is left of a packet that brought no ACK frame.
proof fn lemma_unacked_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !acked_last(a),
    ensures
        settled(h, cfg, l, a),
{
    assert forall|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i]) implies fated(
        h,
        cfg,
        l,
        a,
        pkts(h, a)[i],
    ) is None by {
        lemma_unfated(h, cfg, l, a, pkts(h, a)[i]);
    }
}

/// The acts `a` have an error that a connection may be closed for, and that need not end it (`must_close` has those that must): in a frame
/// (`may_pass`), or in what HTTP/3 read.
#[verifier::opaque]
pub open spec fn passed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| exists|n: int, c: u64| #[trigger] act_broken(h, cfg, a, n, c)
    ||| exists|c: u64| #[trigger] broken(h, cfg, l, a, true, c)
}

/// Act `n` of `a`, from which on the connection only closes, as far as this file tells of it. A packet opened may come with that left to do: it is one
/// more of the datagram that ended the connection, and the acts have none of what recovery did in that unit (`woven::whole_one`).
pub open spec fn turn_told(a: Seq<Act>, n: int) -> bool {
    shut_in(a, n) && match a[n] {
        Act::Sent { ps, .. } => ends_it(ps) && none_from(a, n),
        _ => true,
    }
}

/// No packet is opened from act `i` on.
pub open spec fn none_from(a: Seq<Act>, i: int) -> bool {
    forall|v: int| i <= v < a.len() ==> !((#[trigger] a[v]) is Opened)
}

/// Every such act of the life of a client that stays at one address.
#[verifier::opaque]
pub open spec fn quits_told(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    (exists|x: Addr| #[trigger] one_address(h, l, x)) ==> forall|n: int| 0 <= n < l.acts.len() && turns(#[trigger] l.acts[n])
        ==> settled(h, cfg, l, l.acts.take(n)) || turn_told(l.acts, n)
}

/// The first frame of the datagram is a CONNECTION_CLOSE.
pub open spec fn ends_it(ps: Seq<SpecOutPacket>) -> bool {
    ps.len() > 0 && ps[0].frames.len() > 0 && ps[0].frames[0] is ConnectionClose
}

pub open spec fn turns(x: Act) -> bool {
    x is Tick || x is Opened || x is Sent
}

// =====================================================================================================================
// Of acts
// =====================================================================================================================

/// `settled`, closed.
#[verifier::opaque]
spec fn done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    settled(h, cfg, l, a)
}

/// The acts `xs` are none of recovery's, and no datagram but of closes.
#[verifier::opaque]
spec fn quitting(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> quit_act(#[trigger] xs[i])
}

/// None takes a packet in.
#[verifier::opaque]
spec fn deaf(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !is_rx(#[trigger] xs[i])
}

#[verifier::opaque]
spec fn unsaid(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent)
}

/// All are datagrams that begin with a close.
#[verifier::opaque]
spec fn all_ends(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> ((#[trigger] xs[i]) matches Act::Sent { ps, .. } && ends_it(ps))
}

/// Act `i` of `a`, once it is there.
spec fn turn_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    done(h, cfg, l, a.take(i)) || turn_told(a, i)
}

#[verifier::opaque]
spec fn held_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() && turns(#[trigger] a[i]) ==> turn_ok(h, cfg, l, a, i)
}

/// No datagram went with something left to do: so of a connection that was open before the unit.
#[verifier::opaque]
spec fn pure_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() && turns(#[trigger] a[i]) ==> done(h, cfg, l, a.take(i)) || shut_in(a, i) && !(a[i] is Sent)
}

#[verifier::opaque]
spec fn rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    done(h, cfg, l, a) || shut_in(a, a.len() as int)
}

proof fn lemma_quits_push(b: Seq<Act>, y: Act, m: int)
    requires
        quits(b, m),
        quit_act(y),
    ensures
        quits(b.push(y), m),
{
    let g = b.push(y);
    assert forall|v: int| m <= v < g.len() implies match #[trigger] g[v] {
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => false,
        Act::Sent { ps, .. } => forall|n: int, f: int| 0 <= n < ps.len() && 0 <= f < ps[n].frames.len() ==> #[trigger] ps[n].frames[f] is ConnectionClose,
        _ => true,
    } by {
        if v < b.len() {
            assert(g[v] == b[v]);
        }
    }
}

proof fn lemma_shut_in_push(b: Seq<Act>, y: Act, n: int)
    requires
        shut_in(b, n),
        n <= b.len(),
        quit_act(y),
    ensures
        shut_in(b.push(y), n),
{
    let m = choose|m: int| 0 <= m < n && is_rx(#[trigger] b[m]) && quits(b, m);
    lemma_quits_push(b, y, m);
    assert(b.push(y)[m] == b[m]);
}

/// A datagram of closes, and an act that takes no packet, leave nothing to do.
#[verifier::spinoff_prover]
proof fn lemma_settled_keep(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, y: Act)
    requires
        done(h, cfg, l, f),
        quit_act(y),
        !is_rx(y),
    ensures
        done(h, cfg, l, f.push(y)),
{
    reveal(done);
    let g = f.push(y);
    assert(g.drop_last() =~= f && g.last() == y);
    let (ps, qs) = (pkts(h, f), pkts(h, g));
    assert(tls(h, cfg, l, g) == tls(h, cfg, l, f));
    assert forall|i: int| 0 <= i < qs.len() && #[trigger] qs[i].counts && outstanding(h, cfg, l, g, qs[i]) implies fated(h, cfg, l, g, qs[i]) is None by {
        let x = qs[i];
        if i < ps.len() {
            assert(qs[i] == ps[i]);
            assert(ps[i].counts);
            assert(outstanding(h, cfg, l, f, x)) by {
                if is_acked(f, x.k, x.pn) {
                    let e = choose|e: int| 0 <= e < f.len() && ((#[trigger] f[e]) matches Act::Acked { k: k2, pn: n, .. } && k2 == x.k && n == x.pn);
                    assert(g[e] == f[e]);
                }
                if is_lost(f, x.k, x.pn) {
                    let e = choose|e: int| 0 <= e < f.len() && ((#[trigger] f[e]) matches Act::Lost { k: k2, pn: n, .. } && k2 == x.k && n == x.pn);
                    assert(g[e] == f[e]);
                }
                if discarded(h, cfg, l, f, x.k) && x.k is Initial {
                    let e = choose|e: int| 0 <= e < f.len() && ((#[trigger] f[e]) matches Act::Opened { p, .. } && p.kind is Handshake);
                    assert(g[e] == f[e]);
                }
            }
        } else {
            let p = y->Sent_ps[i - ps.len()];
            assert(all_close(y->Sent_ps));
            assert(p.padding == 0);
            assert forall|e: int| 0 <= e < p.frames.len() implies !quic::payload::ack_eliciting(quic::frame::spec_frame_type(#[trigger] p.frames[e])) by {
                assert(y->Sent_ps[i - ps.len()].frames[e] is ConnectionClose);
            }
            assert(!eliciting(p.frames));
        }
    }
}

/// One more act of a connection that was not open before it.
#[verifier::spinoff_prover]
proof fn lemma_push_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, y: Act)
    requires
        held_ok(h, cfg, l, b),
        rest(h, cfg, l, b),
        quit_act(y),
        !is_rx(y),
        y matches Act::Sent { ps, .. } ==> done(h, cfg, l, b) || ends_it(ps),
    ensures
        held_ok(h, cfg, l, b.push(y)),
        rest(h, cfg, l, b.push(y)),
{
    let g = b.push(y);
    let n = b.len() as int;
    reveal(rest);
    if done(h, cfg, l, b) {
        lemma_settled_keep(h, cfg, l, b, y);
    } else {
        lemma_shut_in_push(b, y, n);
        let m = choose|m: int| 0 <= m < n && is_rx(#[trigger] g[m]) && quits(g, m);
        assert(shut_in(g, n + 1)) by {
            assert(is_rx(g[m]));
        }
    }
    reveal(held_ok);
    assert forall|i: int| 0 <= i < g.len() && turns(#[trigger] g[i]) implies turn_ok(h, cfg, l, g, i) by {
        assert(g.take(i) =~= b.take(i));
        if i < n {
            assert(g[i] == b[i]);
            assert(turn_ok(h, cfg, l, b, i));
            if shut_in(b, i) {
                lemma_shut_in_push(b, y, i);
            }
        } else {
            assert(b.take(n) =~= b);
        }
    }
}

/// One more act of the unit that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_push_pure(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, y: Act)
    requires
        pure_ok(h, cfg, l, b),
        rest(h, cfg, l, b),
        quit_act(y),
        y is Sent ==> done(h, cfg, l, b),
    ensures
        pure_ok(h, cfg, l, b.push(y)),
        rest(h, cfg, l, b.push(y)),
{
    let g = b.push(y);
    let n = b.len() as int;
    reveal(rest);
    if is_rx(y) {
        assert(quits(g, n)) by {
            assert(quits(b, n));
            lemma_quits_push(b, y, n);
        }
        assert(is_rx(g[n]));
        assert(shut_in(g, n + 1));
    } else if done(h, cfg, l, b) {
        lemma_settled_keep(h, cfg, l, b, y);
    }
    if shut_in(b, n) {
        lemma_shut_in_push(b, y, n);
        let m = choose|m: int| 0 <= m < n && is_rx(#[trigger] g[m]) && quits(g, m);
        assert(shut_in(g, n + 1)) by {
            assert(is_rx(g[m]));
        }
    }
    reveal(pure_ok);
    assert forall|i: int| 0 <= i < g.len() && turns(#[trigger] g[i]) implies done(h, cfg, l, g.take(i)) || shut_in(g, i) && !(g[i] is Sent) by {
        assert(g.take(i) =~= b.take(i));
        if i < n {
            assert(g[i] == b[i]);
            if shut_in(b, i) {
                lemma_shut_in_push(b, y, i);
            }
        } else {
            assert(b.take(n) =~= b);
        }
    }
}

proof fn lemma_pure_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        pure_ok(h, cfg, l, a),
    ensures
        held_ok(h, cfg, l, a),
{
    reveal(pure_ok);
    reveal(held_ok);
}

proof fn lemma_all_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        all_settled(h, cfg, l, a),
    ensures
        pure_ok(h, cfg, l, a),
{
    reveal(done);
    reveal(all_settled);
    reveal(pure_ok);
}

/// The acts of a unit that ended an open connection, or the first ones of a life.
#[verifier::spinoff_prover]
proof fn lemma_unit_pure(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        pure_ok(h, cfg, l, b),
        done(h, cfg, l, b),
        quitting(xs) && unsaid(xs),
    ensures
        pure_ok(h, cfg, l, put_all(b, xs)),
        rest(h, cfg, l, put_all(b, xs)),
    decreases xs.len(),
{
    reveal(quitting);
    reveal(unsaid);
    if xs.len() == 0 {
        reveal(rest);
    } else {
        let ys = xs.drop_last();
        let y = xs[xs.len() - 1];
        assert forall|i: int| 0 <= i < ys.len() implies quit_act(#[trigger] ys[i]) && !(ys[i] is Sent) by {
            assert(ys[i] == xs[i]);
        }
        lemma_unit_pure(h, cfg, l, b, ys);
        let f = put_all(b, ys);
        assert(quit_act(y) && !(y is Sent));
        assert(quit_act(moved(f, y)));
        lemma_push_pure(h, cfg, l, f, moved(f, y));
    }
}

/// The acts of a unit on a connection that was not open: no packet, and no datagram but of closes.
#[verifier::spinoff_prover]
proof fn lemma_unit_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        held_ok(h, cfg, l, b),
        rest(h, cfg, l, b),
        quitting(xs) && deaf(xs),
        unsaid(xs) || all_ends(xs),
    ensures
        held_ok(h, cfg, l, put_all(b, xs)),
        rest(h, cfg, l, put_all(b, xs)),
        done(h, cfg, l, b) ==> done(h, cfg, l, put_all(b, xs)),
    decreases xs.len(),
{
    reveal(quitting);
    reveal(deaf);
    reveal(unsaid);
    reveal(all_ends);
    if xs.len() > 0 {
        let ys = xs.drop_last();
        let y = xs[xs.len() - 1];
        assert(forall|i: int| 0 <= i < ys.len() ==> #[trigger] ys[i] == xs[i]);
        lemma_unit_held(h, cfg, l, b, ys);
        let f = put_all(b, ys);
        assert(quit_act(y) && !is_rx(y));
        assert(moved(f, y) == y);
        lemma_push_held(h, cfg, l, f, y);
        if done(h, cfg, l, b) {
            lemma_settled_keep(h, cfg, l, f, y);
        }
    }
}

/// Of the acts woven with the history `r` before the ending packet: the first of the unit's, with that history's steps, leave nothing to
/// do, and the rest stand after them.
spec fn front_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    exists|n: int| 0 <= n <= xs.len() && {
        let f = #[trigger] woven(r, addrs, false, o, b, xs.take(n));
        &&& all_settled(h, cfg, l, f)
        &&& settled(h, cfg, l, f)
        &&& woven(r, addrs, false, o, b, xs) == put_all(f, xs.skip(n))
    }
}

/// The acts of a datagram that ended the connection, where the ones in front leave nothing to do.
#[verifier::spinoff_prover]
proof fn lemma_cut_pure(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        front_done(h, cfg, l, r, addrs, o, b, xs),
        quitting(xs) && unsaid(xs),
    ensures
        pure_ok(h, cfg, l, woven(r, addrs, false, o, b, xs)),
        rest(h, cfg, l, woven(r, addrs, false, o, b, xs)),
{
    let n = choose|n: int| 0 <= n <= xs.len() && {
        let f = #[trigger] woven(r, addrs, false, o, b, xs.take(n));
        &&& all_settled(h, cfg, l, f)
        &&& settled(h, cfg, l, f)
        &&& woven(r, addrs, false, o, b, xs) == put_all(f, xs.skip(n))
    };
    let f = woven(r, addrs, false, o, b, xs.take(n));
    let us = xs.skip(n);
    assert(quitting(us) && unsaid(us)) by {
        reveal(quitting);
        reveal(unsaid);
        assert forall|i: int| 0 <= i < us.len() implies quit_act(#[trigger] us[i]) && !(us[i] is Sent) by {
            assert(us[i] == xs[n + i]);
        }
    }
    lemma_all_held(h, cfg, l, f);
    assert(done(h, cfg, l, f)) by {
        reveal(done);
    }
    lemma_unit_pure(h, cfg, l, f, us);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A closing connection's datagram begins with a close, and one that ended otherwise sends none.
#[verifier::spinoff_prover]
proof fn lemma_closing_out(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, r, out),
        !(old.h3s.conn.v_phase_spec() is Open),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
        r is None ==> new.h3s.conn.v_out_log() == old.h3s.conn.v_out_log(),
        r is Some ==> exists|d: SpecOutDatagram| closes_it(d) && new.h3s.conn.v_out_log() == #[trigger] old.h3s.conn.v_out_log().push(d),
{
    let (m, dg) = crate::shut::lemma_step_opened(old, now, new, r, out);
    lemma_closing_poll(m, now, new, dg);
}

#[verifier::spinoff_prover]
proof fn lemma_closing_poll(m: SpecQuicServer, now: u64, new: SpecQuicServer, dg: Option<SpecOutDatagram>)
    requires
        h3s_step_transmit(m.h3s, new.h3s, now, dg),
        !(m.h3s.conn.v_phase_spec() is Open),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
        dg is None ==> new.h3s.conn.v_out_log() == m.h3s.conn.v_out_log(),
        dg matches Some(d) ==> closes_it(d) && new.h3s.conn.v_out_log() == m.h3s.conn.v_out_log().push(d),
{
    hide(conn_step_poll_transmit);
    reveal(h3s_step_transmit);
    let (c, n) = (m.h3s.conn, new.h3s.conn);
    quictls::shut::lemma_polled_close(c, n, now, dg);
    if let Some(d) = dg {
        lemma_poll_told(c, n, now, d);
    }
}

proof fn lemma_poll_told(c: SpecConn, n: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(c, n, now, Some(d)),
    ensures
        quic::api_spec::conn_vocab::v_transmit_ok(c, n, d),
        c.v_phase_spec() is Open || c.v_phase_spec() is Closing,
{
    lemma_unfold_v_transmit_ok(c, n, d);
}

/// The datagrams of a transmit unit on a connection that was not open.
#[verifier::spinoff_prover]
proof fn lemma_closing_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= i < chain.len(),
    ensures
        !(chain[i].h3s.conn.v_phase_spec() is Open),
        old.slots[c].q.h3s.conn.v_out_log().len() <= chain[i].h3s.conn.v_out_log().len(),
        forall|v: int| old.slots[c].q.h3s.conn.v_out_log().len() <= v < chain[i].h3s.conn.v_out_log().len() ==> closes_it(#[trigger] chain[i].h3s.conn.v_out_log()[v]),
    decreases i,
{
    if i > 0 {
        lemma_closing_chain(old, c, now, new, chain, paths, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        let k = new.hist.len() - old.hist.len();
        if i <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            let b = new.hist[old.hist.len() + i - 1]->Sent_bytes;
            lemma_closing_out(p, now, q, Some(paths[i - 1]), b);
        } else if !(k > 0 && chain[k + 1] == chain[k]) {
            lemma_closing_out(p, now, q, None, Seq::empty());
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_closing_logs(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (s, t) = (old.slots[c].q.h3s.conn.v_out_log(), new.slots[c].q.h3s.conn.v_out_log());
            t.len() == s.len() + (new.hist.len() - old.hist.len()) && forall|v: int| s.len() <= v < t.len() ==> closes_it(#[trigger] t[v])
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_closing_chain(old, c, now, new, chain, paths, k + 1);
    lemma_chain_len(old, c, now, new, chain, paths, k);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_closing_chain(old, c, now, new, chain, paths, k);
        lemma_closing_out(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sent_more(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        u matches Unit::Transmit { slot, .. } && slot == c,
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
    ensures
        acts_next(old, u, new, w).ls[w.who[c]].acts == w.ls[w.who[c]].acts + sent_acts(
            old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, u->Transmit_now, new)),
{
    reveal(moved_next);
    reveal(acts_next);
    assert(acts_next(old, u, new, w) == sent_next(old, new, w, c, u->Transmit_now));
}

/// So of the acts that the unit gives its life.
#[verifier::spinoff_prover]
proof fn lemma_closing_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            forall|v: int| w.ls[j].acts.len() <= v < w2.ls[j].acts.len() ==> ((#[trigger] w2.ls[j].acts[v]) matches Act::Sent { ps, .. } ==> ends_it(ps))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (j, now) = (w.who[c], u->Transmit_now);
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_sent_slot(old, u, new, w);
    assert(sent_ok(old, c, now, new));
    lemma_closing_logs(old, c, now, new);
    let k = new.hist.len() - old.hist.len();
    let (q0, q1) = (old.slots[c].q, new.slots[c].q);
    let m = q0.h3s.conn.v_out_log().len() as int;
    assert(q1.h3s.conn.v_out_log().len() == m + k);
    lemma_view_leads(h, cfg, run, units, i, c);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    let xs = sent_acts(old.hist.len() as int, q0, q1, k, crate::sealed::unit_gens(old, c, now, new));
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_sent_more(old, u, new, w, c);
    assert(w2.ls[j].acts == acts_next(old, u, new, w).ls[j].acts);
    assert forall|v: int| w.ls[j].acts.len() <= v < w2.ls[j].acts.len() implies ((#[trigger] w2.ls[j].acts[v]) matches Act::Sent { ps, .. } ==> ends_it(ps)) by {
        let e = v - w.ls[j].acts.len();
        assert(w2.ls[j].acts[v] == xs[e]);
        assert(closes_it(q1.h3s.conn.v_out_log()[m + e]));
    }
}

proof fn lemma_chain_len(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        chain[i].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + i,
    decreases i,
{
    if i > 0 {
        lemma_chain_len(old, c, now, new, chain, paths, i - 1);
        lemma_closing_chain(old, c, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
        lemma_closing_out(chain[i - 1], now, chain[i], Some(paths[i - 1]), new.hist[old.hist.len() + i - 1]->Sent_bytes);
    }
}

/// The whole acts of life `j` before unit `i`.
spec fn had(run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int) -> Seq<Act> {
    if j < led_of(run, units, i).0.ls.len() {
        whole_of(run, units, i)[j]
    } else {
        Seq::empty()
    }
}

/// Those that unit `i` gave it, but for loss recovery's.
#[verifier::opaque]
spec fn gained(run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int) -> Seq<Act> {
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    w2.ls[j].acts.skip(if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 })
}

/// Life `j` is led at view `k` by an open connection.
#[verifier::opaque]
spec fn up(run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int) -> bool {
    let w = led_of(run, units, k).0;
    led(w, j) && run[k].slots[leader(w, j)].q.h3s.conn.v_phase_spec() is Open
}

/// How many acts life `j` had before unit `i`.
spec fn held(run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int) -> int {
    let w = led_of(run, units, i).0;
    if j < w.ls.len() {
        w.ls[j].acts.len() as int
    } else {
        0
    }
}

/// Where the acts of the unit stand.
#[verifier::spinoff_prover]
proof fn lemma_gained(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
    ensures
        gained(run, units, i, j).len() == led_of(run, units, i + 1).0.ls[j].acts.len() - held(run, units, i, j),
        forall|v: int| 0 <= v < gained(run, units, i, j).len() ==> #[trigger] gained(run, units, i, j)[v] == led_of(run, units, i + 1).0.ls[j].acts[held(run, units, i, j) + v],
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_unit_grew(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, j);
    reveal(gained);
}

/// Unit `i` sent on the slot that leads life `j`, which was open before it and is not after.
spec fn ended(run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int) -> bool {
    let w = led_of(run, units, i).0;
    &&& units[i] is Transmit
    &&& w.who.contains_key(units[i]->Transmit_slot) && w.who[units[i]->Transmit_slot] == j
    &&& run[i].slots[units[i]->Transmit_slot].q.h3s.conn.v_phase_spec() is Open
    &&& !(run[i + 1].slots[units[i]->Transmit_slot].q.h3s.conn.v_phase_spec() is Open)
}

#[verifier::spinoff_prover]
proof fn lemma_whole_put(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !up(run, units, i + 1, j),
        !ended(run, units, i, j),
        !cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        whole_of(run, units, i + 1)[j] == put_all(had(run, units, i, j), gained(run, units, i, j)),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(!crate::judged_run::ends_here(old, u, new, w2, j)) by {
        if crate::judged_run::ends_here(old, u, new, w2, j) {
            lemma_transmit_acts(h, cfg, run, units, i, j);
            assert(w2.who[leader(w2, j)] == j);
        }
    }
    assert(!(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)) by {
        reveal(up);
    }
    crate::judged_run::lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
    reveal(gained);
}

proof fn lemma_nothing(xs: Seq<Act>)
    requires
        xs.len() == 0,
    ensures
        quitting(xs) && unsaid(xs) && deaf(xs) && all_ends(xs),
{
    reveal(quitting);
    reveal(unsaid);
    reveal(deaf);
    reveal(all_ends);
}

/// A datagram ends only a connection that was open: no life is woven so that had none before the unit.
#[verifier::spinoff_prover]
proof fn lemma_not_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !up(run, units, i, j),
    ensures
        !cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    if cuts_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_cuts_shape(h, old, u, new, w, w2, whole_of(run, units, i), j);
        lemma_view_leads(h, cfg, run, units, i, c);
        reveal(up);
    }
}

/// What a unit does to a life with no open connection after it.
#[verifier::spinoff_prover]
proof fn lemma_unit_shape(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !up(run, units, i + 1, j),
    ensures
        !ended(run, units, i, j) && !cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j) ==> whole_of(run, units, i + 1)[j]
            == put_all(had(run, units, i, j), gained(run, units, i, j)),
        !up(run, units, i, j) ==> !ended(run, units, i, j),
        !(units[i] is Transmit) ==> quitting(gained(run, units, i, j)) && unsaid(gained(run, units, i, j)),
        units[i] is Transmit ==> j < led_of(run, units, i).0.ls.len(),
        units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] != j ==> gained(run, units, i, j).len() == 0,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let xs = gained(run, units, i, j);
    let n = held(run, units, i, j);
    lemma_gained(h, cfg, run, units, i, j);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_unit_grew(h, old, u, new, w, w2, j);
    if !ended(run, units, i, j) {
        if !cuts_here(old, u, new, w2, j) {
            lemma_whole_put(h, cfg, run, units, i, j);
        }
    } else {
        let d = u->Transmit_slot;
        lemma_view_leads(h, cfg, run, units, i, d);
        assert(up(run, units, i, j)) by {
            reveal(up);
        }
    }
    lemma_plain_upto(h, cfg, run, units, i + 1);
    if u is Transmit {
        lemma_transmit_acts(h, cfg, run, units, i, j);
    } else {
        assert forall|v: int| 0 <= v < xs.len() implies quit_act(#[trigger] xs[v]) && !(xs[v] is Sent) by {
            assert(xs[v] == w2.ls[j].acts[n + v]);
            reveal(all_plain);
            reveal(plain_acts);
            assert(plain_acts(w2.ls[j].acts));
        }
        reveal(quitting);
        reveal(unsaid);
    }
}

/// A connection that is not open takes nothing in.
#[verifier::spinoff_prover]
proof fn lemma_unit_deaf_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        !up(run, units, i, j),
    ensures
        j < led_of(run, units, i + 1).0.ls.len(),
        deaf(gained(run, units, i, j)),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let n = w.ls[j].acts.len() as int;
    reveal(deaf);
    let xs = gained(run, units, i, j);
    crate::slept::lemma_led_lens(h, cfg, run, units, i, i + 1);
    lemma_went_on(h, cfg, run, units, i);
    lemma_gained(h, cfg, run, units, i, j);
    if !led(w, j) {
        assert(!led(w2, j)) by {
            lemma_leads_back(h, cfg, run, units, i, j);
        }
    }
    if !led(w2, j) {
        lemma_dropped_acts(h, old, u, new, w, w2, j);
        assert forall|v: int| 0 <= v < xs.len() implies !is_rx(#[trigger] xs[v]) by {
            assert(xs[v] == w2.ls[j].acts[n + v]);
        }
    } else {
        let c = leader(w, j);
        assert(!(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
            reveal(up);
        }
        crate::over::lemma_over(h, cfg, run, units, ts, i, c, j);
        crate::received::lemma_lives_then(h, cfg, run, units, ts, i + 1, j);
        assert(life_grows(w2.ls[j], ts[j]));
        assert forall|v: int| 0 <= v < xs.len() implies !is_rx(#[trigger] xs[v]) by {
            assert(xs[v] == w2.ls[j].acts[n + v]);
            assert(ts[j].acts.take(w2.ls[j].acts.len() as int)[n + v] == ts[j].acts[n + v]);
        }
    }
}

/// Who leads a life that was there led it before.
#[verifier::spinoff_prover]
proof fn lemma_leads_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
    ensures
        led(led_of(run, units, i + 1).0, j) ==> led(led_of(run, units, i).0, j),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    if led(w2, j) {
        let c = leader(w2, j);
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(run[i], w)) by {
            reveal(unit_at);
        }
        assert(w2.who == acts_next(run[i], units[i], run[i + 1], w).who) by {
            reveal(led_next);
        }
        lemma_who(run[i], units[i], run[i + 1], w, c);
        assert(w.who.contains_key(c) && w.who[c] == j);
    }
}

/// Closes, sent by a connection that had everything done.
#[verifier::spinoff_prover]
proof fn lemma_sents_pure(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        pure_ok(h, cfg, l, b),
        done(h, cfg, l, b),
        forall|i: int| 0 <= i < xs.len() ==> quit_act(#[trigger] xs[i]) && xs[i] is Sent,
    ensures
        pure_ok(h, cfg, l, put_all(b, xs)),
        done(h, cfg, l, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies quit_act(#[trigger] ys[i]) && ys[i] is Sent by {
            assert(ys[i] == xs[i]);
        }
        lemma_sents_pure(h, cfg, l, b, ys);
        let y = xs[xs.len() - 1];
        assert(quit_act(y) && y is Sent);
        reveal(rest);
        lemma_push_pure(h, cfg, l, put_all(b, ys), y);
        lemma_settled_keep(h, cfg, l, put_all(b, ys), y);
    }
}

/// The closes of a transmit unit on a connection that was not open: each is quit.
#[verifier::spinoff_prover]
proof fn lemma_shut_sends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        0 <= j < led_of(run, units, i).0.ls.len(),
        !up(run, units, i, j),
        !up(run, units, i + 1, j),
    ensures
        quitting(gained(run, units, i, j)) && all_ends(gained(run, units, i, j)),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let c = units[i]->Transmit_slot;
    let xs = gained(run, units, i, j);
    let m = w.ls[j].acts.len() as int;
    lemma_transmit_acts(h, cfg, run, units, i, j);
    reveal(quitting);
    reveal(all_ends);
    lemma_gained(h, cfg, run, units, i, j);
    if w.who[c] == j {
        lemma_view_leads(h, cfg, run, units, i, c);
        assert(!(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open) && (w2.who.contains_key(c) && leader(w2, j) == c && led(w2, j) ==> !(
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open))) by {
            reveal(up);
        }
        lemma_unit_at(h, cfg, run, units, i);
        lemma_leads(run[i], units[i], run[i + 1], w, w2, h, c);
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        lemma_closing_acts(h, cfg, run, units, i, c);
        assert forall|v: int| 0 <= v < xs.len() implies quit_act(#[trigger] xs[v]) && xs[v] is Sent && ends_it(xs[v]->Sent_ps) by {
            reveal(closes_from);
            assert(xs[v] == w2.ls[j].acts[m + v]);
        }
    } else {
        assert(xs.len() == 0);
    }
}

/// The slot that leads a life is the one that does.
proof fn lemma_view_leads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        led(led_of(run, units, i).0, led_of(run, units, i).0.who[c]),
        leader(led_of(run, units, i).0, led_of(run, units, i).0.who[c]) == c,
        run[i].slots.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    lemma_led_heard(h, cfg, run, units, i);
    assert(run[i].slots.dom().contains(c)) by {
        assert(w.who.dom().contains(c));
    }
    assert(led(w, w.who[c]));
    let d = leader(w, w.who[c]);
    assert(w.who.contains_key(d) && w.who[d] == w.who[c]);
}

/// At a view of an open connection everything is done.
#[verifier::spinoff_prover]
proof fn lemma_home_done(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        pure_ok(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        done(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    lemma_home_settled(h, cfg, ls, run, units, k, c, x);
    reveal(done);
    lemma_all_held(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
}

/// What a transmit unit sent that ended an open connection: datagrams with everything done, and then closes.
#[verifier::spinoff_prover]
proof fn lemma_transmit_pure(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let g = whole_of(run, units, i + 1)[j];
            pure_ok(h, cfg, ls[j], g) && done(h, cfg, ls[j], g)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    lemma_home_settled(h, cfg, ls, run, units, i, c, x);
    if y.n <= m {
        reveal(done);
        lemma_all_held(h, cfg, l, b);
        lemma_sents_pure(h, cfg, l, b, xs);
    } else {
        let n = y.n - m;
        let (zs, us) = (xs.take(n), xs.skip(n));
        let f = woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
        crate::ending_home::lemma_ending_stays(h, cfg, ls, run, units, i, c, x, y);
        crate::ending_home::lemma_ended_ruled(h, cfg, ls, run, units, i, c, x, y);
        assert forall|v: int| 0 <= v < us.len() implies quit_act(#[trigger] us[v]) && us[v] is Sent by {
            assert(us[v] == xs[n + v]);
        }
        reveal(done);
        lemma_all_held(h, cfg, l, f);
        lemma_sents_pure(h, cfg, l, f, us);
    }
}

/// `ts` are the lives of the run in the end.
#[verifier::opaque]
spec fn lives_so(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>) -> bool {
    server_ok_run(h, cfg, run, units) && lives_are(run, units, ts)
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_held_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, j: int, x: Addr)
    requires
        lives_so(h, cfg, run, units, ts),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        tps_as(led_of(run, units, k).0, ls),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        held_ok(h, cfg, ls[j], whole_of(run, units, k)[j]),
        rest(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(lives_so);
    }
    let l = ls[j];
    if up(run, units, k, j) {
        reveal(up);
        lemma_home_done(h, cfg, ls, run, units, k, leader(led_of(run, units, k).0, j), x);
        lemma_pure_held(h, cfg, l, whole_of(run, units, k)[j]);
        reveal(rest);
    } else {
        let i = k - 1;
        lemma_unit_shape(h, cfg, run, units, i, j);
        let (b, xs) = (had(run, units, i, j), gained(run, units, i, j));
        if j >= led_of(run, units, i).0.ls.len() {
            assert(!up(run, units, i, j)) by {
                reveal(up);
                if led(led_of(run, units, i).0, j) {
                    lemma_view_leads(h, cfg, run, units, i, leader(led_of(run, units, i).0, j));
                }
            }
            lemma_not_cut(h, cfg, run, units, i, j);
            lemma_none_yet(h, cfg, l);
            lemma_unit_pure(h, cfg, l, b, xs);
            lemma_pure_held(h, cfg, l, put_all(b, xs));
        } else {
            lemma_stayed_at(h, cfg, run, units, ls, i, k, j, x);
            if up(run, units, i, j) {
                lemma_ended_now(h, cfg, run, units, ts, ls, i, j, x);
            } else {
                lemma_held_upto(h, cfg, run, units, ts, ls, i, j, x);
                lemma_ended_on(h, cfg, run, units, ts, ls, i, j, x);
            }
        }
    }
}

proof fn lemma_none_yet(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        done(h, cfg, l, Seq::empty()),
        pure_ok(h, cfg, l, Seq::empty()),
{
    reveal(done);
    reveal(pure_ok);
}

proof fn lemma_whole_next_of(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
    ensures
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0,
            whole_of(run, units, i)),
{
}

/// The unit that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_ended_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        stayed(h, led_of(run, units, i).0, j, x),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        up(run, units, i, j),
        !up(run, units, i + 1, j),
    ensures
        held_ok(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
        rest(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    let w = led_of(run, units, i).0;
    let c = leader(w, j);
    let (b, xs) = (had(run, units, i, j), gained(run, units, i, j));
    lemma_unit_shape(h, cfg, run, units, i, j);
    if units[i] is Transmit && w.who[units[i]->Transmit_slot] == j {
        let d = units[i]->Transmit_slot;
        lemma_transmit_acts(h, cfg, run, units, i, j);
        lemma_view_leads(h, cfg, run, units, i, d);
        lemma_view_leads(h, cfg, run, units, i + 1, d);
        assert(run[i].slots[d].q.h3s.conn.v_phase_spec() is Open && !(run[i + 1].slots[d].q.h3s.conn.v_phase_spec() is Open)) by {
            reveal(up);
        }
        assert(ended(run, units, i, j));
        lemma_transmit_pure(h, cfg, ls, run, units, i, d, x);
        reveal(rest);
        lemma_pure_held(h, cfg, l, whole_of(run, units, i + 1)[j]);
    } else {
        assert(led(w, j) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open) by {
            reveal(up);
        }
        lemma_home_done(h, cfg, ls, run, units, i, c, x);
        if units[i] is Transmit {
            lemma_nothing(xs);
        }
        assert(!ended(run, units, i, j));
        let (old, u, new) = (run[i], units[i], run[i + 1]);
        let w2 = led_of(run, units, i + 1).0;
        if cuts_here(old, u, new, w2, j) {
            let d = leader(w2, j);
            lemma_unit_at(h, cfg, run, units, i);
            lemma_cuts_shape(h, old, u, new, w, w2, whole_of(run, units, i), j);
            let (z, o) = (cut_ld(old, u->Datagram_now, new, d), old.slots[d].q.h3s.conn.ld.steps.len() as int);
            assert(front_done(h, cfg, l, z, new.slots[d].addrs, o, b, xs)) by {
                let (zs, us) = lemma_cut_done(h, cfg, ls, run, units, i, j, x);
                let n = zs.len() as int;
                assert(xs == zs + us) by {
                    reveal(gained);
                }
                assert(xs.take(n) =~= zs && xs.skip(n) =~= us);
            }
            lemma_cut_pure(h, cfg, l, z, new.slots[d].addrs, o, b, xs);
            lemma_whole_next_of(run, units, i);
            assert(whole_of(run, units, i + 1)[j] == woven(z, new.slots[d].addrs, false, o, b, xs)) by {
                reveal(gained);
                assert(j < w.ls.len() && b == whole_of(run, units, i)[j]);
            }
            lemma_pure_held(h, cfg, l, whole_of(run, units, i + 1)[j]);
        } else {
            lemma_unit_pure(h, cfg, l, b, xs);
            lemma_pure_held(h, cfg, l, put_all(b, xs));
        }
    }
}

/// A unit after that.
#[verifier::spinoff_prover]
proof fn lemma_ended_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ls),
        stayed(h, led_of(run, units, i).0, j, x),
        !up(run, units, i, j),
        !up(run, units, i + 1, j),
        held_ok(h, cfg, ls[j], whole_of(run, units, i)[j]),
        rest(h, cfg, ls[j], whole_of(run, units, i)[j]),
    ensures
        held_ok(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
        rest(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (b, xs) = (had(run, units, i, j), gained(run, units, i, j));
    lemma_unit_shape(h, cfg, run, units, i, j);
    lemma_unit_deaf_on(h, cfg, run, units, ts, i, j);
    lemma_not_cut(h, cfg, run, units, i, j);
    if units[i] is Transmit {
        lemma_shut_sends(h, cfg, run, units, i, j);
    }
    lemma_unit_held(h, cfg, ls[j], b, xs);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Every life of an account is so.
#[verifier::spinoff_prover]
pub proof fn lemma_quits_told(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.whole().len(),
    ensures
        quits_told(h, cfg, y.whole()[j]),
{
    reveal(accounted_by);
    let (run, units, ts, ls) = (y.run, y.units, y.ls, y.whole());
    let m = ls[j];
    if exists|x: Addr| #[trigger] one_address(h, m, x) {
        let x = choose|x: Addr| #[trigger] one_address(h, m, x);
        let n = units.len() as int;
        lemma_stayed_end(h, cfg, run, units, ts, j, x);
        assert(led_of(run, units, n).0.ls == ts) by {
            reveal(lives_are);
        }
        assert(tps_as(led_of(run, units, n).0, ls)) by {
            assert forall|v: int| 0 <= v < ts.len() implies (#[trigger] ts[v]).tp == ls[v].tp by {
                reveal(same_lives);
                reveal(same_life);
            }
        }
        assert(m.acts == whole_of(run, units, n)[j]);
        assert(lives_so(h, cfg, run, units, ts)) by {
            reveal(lives_so);
        }
        lemma_held_upto(h, cfg, run, units, ts, ls, n, j, x);
        assert forall|e: int| 0 <= e < m.acts.len() && turns(#[trigger] m.acts[e]) implies settled(h, cfg, m, m.acts.take(e)) || turn_told(m.acts, e) by {
            reveal(held_ok);
            reveal(done);
            assert(turn_ok(h, cfg, m, m.acts, e));
        }
    }
    reveal(quits_told);
}

/// So a datagram, and a packet opened but for one more of the datagram that ended the connection, behind an ACK frame.
#[verifier::spinoff_prover]
pub proof fn lemma_quits_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        quits_told(h, cfg, l),
        closes_known(h, cfg, l),
        exists|x: Addr| #[trigger] one_address(h, l, x),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent || l.acts[n] is Opened,
        quits(l.acts, n),
    ensures
        settled(h, cfg, l, l.acts.take(n)) || shuts(h, cfg, l, l.acts.take(n), l.acts[n]) || l.acts[n] is Opened && shut_in(l.acts, n)
            && acked_last(l.acts.take(n)),
{
    lemma_told_of(h, cfg, l, n);
    if !acked_last(l.acts.take(n)) {
        lemma_unacked_settled(h, cfg, l, l.acts.take(n));
    }
    if !settled(h, cfg, l, l.acts.take(n)) && l.acts[n] is Sent {
        assert(dgram_closes(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps)) by {
            assert(l.acts[n] is Sent);
        }
        lemma_close_shuts(h, cfg, l, n);
    }
}

proof fn lemma_told_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        quits_told(h, cfg, l),
        exists|x: Addr| #[trigger] one_address(h, l, x),
        0 <= n < l.acts.len(),
        turns(l.acts[n]),
    ensures
        settled(h, cfg, l, l.acts.take(n)) || turn_told(l.acts, n),
{
    reveal(quits_told);
}

/// A datagram of closes after which nothing of an open connection comes: the reason its close names holds.
#[verifier::spinoff_prover]
proof fn lemma_close_shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Sent { ps, .. } && ends_it(ps) && dgram_closes(h, cfg, l, l.acts.take(n), ps),
        none_from(l.acts, n),
        quits(l.acts, n),
    ensures
        shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    let a = l.acts.take(n);
    let ps = l.acts[n]->Sent_ps;
    assert(ps[0].frames[0] is ConnectionClose);
    assert(a.take(n) =~= a);
    assert(shut_from(h, cfg, l, a, n)) by {
        assert(!works_on(a, n));
    }
    assert(!works_on(l.acts, n)) by {
        if works_on(l.acts, n) {
            let i = choose|i: int| n <= i < l.acts.len() && #[trigger] live_act(l.acts[i]);
            assert(l.acts[i] is Sent);
        }
    }
    assert(only_closes(ps));
    reveal(shuts);
}

} // verus!
