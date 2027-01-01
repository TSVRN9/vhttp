//! The client's Stateless Resets in the server's own lives (RFC 9000 §10.3.1): a life has a `Reset` act only for a datagram that came in
//! the turn it is in and ended in the token of an ID that the client gave it, that it had sent to and not retired (`master::reset_ok`), and
//! no datagram resets two connections, or resets one and is another's packet.
//!
//! `exact::said_acts` ends a life so when the unit left its connection draining, though it had not closed and the client had not closed
//! it (`exact::reset_now`). That only the token of such an ID does this is quic's (`rfc_resets::reset_told`), of its own logs; here it is
//! said of the acts, which are those logs. By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::*;
use crate::exact::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::gone_told::run_told;
use quictls::why_known::reasoned_by;
use crate::told_clean::{lemma_run_step, lemma_run_told, lemma_run_turn, lemma_run_view, told_run};
use crate::wrote::*;
use crate::strip::{starts, strip};
use quic::codes::INTERNAL_ERROR;
use quic::payload::PacketKind;
use crate::tabled::done_posn;
use crate::tabled_chain::done_full;
use crate::woven::{put_all, whole, whole_of};
use crate::moved_over::{reason_moves, said_from};
use crate::over_why::{close_moves, read_ground};
use crate::shut_silent::full_moves;
use quic::cid_went::gone_under;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::rfc_cids::{gives, told_prior};
use quic::rfc_conn::{frames_of as rx_specs, log_frames, rx_of};
use quic::rfc_resets::{held_at, reset_by as token_by, reset_told, token_held};
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_credit::plain_frames;
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_view::SpecRand;
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::glue::TlsCall;
use quic::datagram::SpecPlain;
use crate::reset_drain::*;
use quictls::resets::{lemma_receive_drained, lemma_reset_drained, quiet, tail_of};

verus! {

// =====================================================================================================================
// What is said of a life
// =====================================================================================================================

/// What `act_ok` asks of a `Reset`, of every one of life `l`.
#[verifier::opaque]
pub open spec fn acts_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Reset { at } ==> this_turns(h, l.acts.take(i), at) && (reset_ok(
        h, l.acts.take(i), at) || reset_shut_ok(h, cfg, l, l.acts.take(i), at)))
}

/// `reset_shut_ok` of act `i` of the plain list `a` of `l`, with what the whole life `m` needs for the reason of the end too: either the
/// reason is one that `m` has as well (`moved_over::said_from`), or the server closed over a table that only the list with loss recovery's
/// acts shows full (`done_full`), and the `Reset` is past that place in it.
pub open spec fn reset_shut_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, i: int, at: int) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv
    &&& exists|to: Addr| #[trigger] is_held_to(h, a.take(i), ev_data(h[at]), to)
    &&& (exists|n: int| #[trigger] said_from(h, cfg, l, m, a.take(i), n)) || exists|t: int| #[trigger] done_posn(h, cfg, m, a, i, t)
}

/// `acts_reset` of the plain life `l`, with that one ground taken from the whole life `m` (`blind_early::lemma_rest_reset`).
#[verifier::opaque]
pub open spec fn acts_reset_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Reset { at } ==> this_turns(h, l.acts.take(i), at) && (reset_ok(
        h, l.acts.take(i), at) || reset_shut_beside(h, cfg, l, m, l.acts, i, at)))
}

/// If act `i` of life `j` is a `Reset`, its datagram is one of the first `n` events, and reset this one.
pub open spec fn reset_held(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, n: int, w: World, j: int, i: int) -> bool {
    w.ls[j].acts[i] matches Act::Reset { at } ==> {
        &&& 0 <= at < n
        &&& this_turns(h, w.ls[j].acts.take(i), at)
        &&& reset_ok(h, w.ls[j].acts.take(i), at) || reset_shut_beside(h, cfg, ls[j], ms[j], w.ls[j].acts, i, at)
    }
}

/// No life but `j` takes `h[at]`.
pub open spec fn others_leave(w: World, j: int, at: int) -> bool {
    forall|x: int, m: int| 0 <= x < w.ls.len() && 0 <= m < w.ls[x].acts.len() && x != j ==> !#[trigger] takes(w.ls[x].acts[m], at)
}

/// Another life that was given `h[at]` keeps no datagram from before it, so no pump of its opens it.
pub open spec fn none_kept(s: SpecServer, w: World, j: int, at: int) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] != j && w.owner.contains_key(at) && w.owner[at] == w.who[c]
        && s.slots[c].q.stash is Some ==> exists|x: int| at < x && #[trigger] kept_at(s.hist, w.owner, w.who[c], s.slots[c], x)
}

/// `h[at]`, which reset life `j`, is no other life's, now or later.
#[verifier::opaque]
pub open spec fn apart(s: SpecServer, w: World, j: int, at: int) -> bool {
    others_leave(w, j, at) && none_kept(s, w, j, at)
}

/// So it is of all of `w`.
#[verifier::opaque]
spec fn all_held(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, s: SpecServer, w: World) -> bool {
    &&& forall|j: int, i: int| 0 <= j < w.ls.len() && 0 <= i < w.ls[j].acts.len() ==> #[trigger] reset_held(h, cfg, ls, ms, s.hist.len() as int, w, j, i)
    &&& forall|j: int, i: int| 0 <= j < w.ls.len() && 0 <= i < w.ls[j].acts.len() && (#[trigger] w.ls[j].acts[i]) is Reset ==> apart(s, w, j,
        w.ls[j].acts[i]->Reset_at)
}

// =====================================================================================================================
// The token, by the acts
// =====================================================================================================================

/// Datagram `x` that a life sent is one of its acts.
proof fn lemma_sent_act(a: Seq<Act>, x: int) -> (n: int)
    requires
        0 <= x < sents(a).len(),
    ensures
        0 <= n < a.len(),
        a[n] matches Act::Sent { ps, .. } && ps == sents(a)[x],
    decreases a.len(),
{
    let b = a.drop_last();
    if a.last() is Sent && x == sents(a).len() - 1 {
        a.len() - 1
    } else {
        let n = lemma_sent_act(b, x);
        assert(a[n] == b[n]);
        n
    }
}

proof fn lemma_times_in(fs: Seq<Fr>, f: SpecFrame) -> (i: int)
    requires
        times_in(fs, f) > 0,
    ensures
        0 <= i < fs.len() && fs[i].f == f,
    decreases fs.len(),
{
    if fs.last().f == f {
        fs.len() - 1
    } else {
        lemma_times_in(fs.drop_last(), f)
    }
}

/// The connection `q`, whose logs are the acts `a`, was told the token `t`: the acts have it as `is_reset_to` does.
pub proof fn lemma_token_acts(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, d: Seq<u8>)
    requires
        bare(frames_in(h, a)) == rx_specs(rx_of(q.h3s.conn.rx_log)),
        sents(a) == sent_log(q),
        d.len() >= 21,
        reset_told(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)),
    ensures
        exists|to: Addr| #[trigger] is_reset_to(h, a, d, to),
{
    let (v, t, fs) = (q.h3s.conn, d.skip(d.len() - 16), frames_in(h, a));
    let (g, out) = (rx_specs(rx_of(v.rx_log)), v.out_log);
    assert(t =~= d.subrange(d.len() - 16, d.len() as int));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let (i, s, c) = choose|i: int, s: u64, c: Seq<u8>| #[trigger] token_by(g, out, i, s, c, t);
    assert(bare(fs)[i] == fs[i].f);
    lemma_out_log(h, a, out);
    if we_retired(h, a, s) {
        let f = SpecFrame::RetireConnectionId(s);
        if times_in(frames_out(h, a), f) > 0 {
            let k = lemma_times_in(frames_out(h, a), f);
            assert(bare(frames_out(h, a))[k] == f);
        } else {
            crate::frame_ends::lemma_seqs(fs);
            assert(told_to_retire(fs, s));
        }
        assert(false);
    }
    let x = choose|x: int| 0 <= x < out.len() && (#[trigger] out[x]).packets.len() > 0 && out[x].packets[0].dcid == c;
    assert(sent_log(q)[x] == out[x].packets);
    let n = lemma_sent_act(a, x);
    let to = ev_peer(h[a[n]->Sent_at]);
    assert(sent_with(h, a[n], c, to));
    assert(is_reset_to(h, a, d, to));
}

/// Where frame `k` of `plain_frames(ps)` comes from.
proof fn lemma_plain_from(ps: Seq<SpecPlain>, k: int) -> (x: (int, int))
    requires
        0 <= k < plain_frames(ps).len(),
    ensures
        0 <= x.0 < ps.len(),
        0 <= x.1 < ps[x.0].frames.len(),
        ps[x.0].frames[x.1] == plain_frames(ps)[k],
    decreases ps.len(),
{
    let b = ps.drop_last();
    if k < plain_frames(b).len() {
        let x = lemma_plain_from(b, k);
        assert(b[x.0] == ps[x.0]);
        x
    } else {
        (ps.len() - 1, k - plain_frames(b).len())
    }
}

/// The packets taken before entry `n` of the log `x`, which takes one, are the first of those it took, and not all.
proof fn lemma_got_before(x: Seq<TlsCall>, n: int)
    requires
        0 <= n < x.len(),
        x[n] is Got,
    ensures
        got_pkts(x.take(n)).len() < got_pkts(x).len(),
        got_pkts(x.take(n)).is_prefix_of(got_pkts(x)),
    decreases x.len(),
{
    let b = x.drop_last();
    if n == x.len() - 1 {
        assert(b =~= x.take(n));
    } else {
        assert(b[n] == x[n]);
        assert(b.take(n) =~= x.take(n));
        lemma_got_before(b, n);
    }
}

/// A connection that has ended, whose logs are the acts `a`, still looks for the token at the end of `d`: the acts have it as
/// `is_held_to` does (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
pub proof fn lemma_held_acts(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, d: Seq<u8>)
    requires
        bare(frames_in(h, a)) == plain_frames(rx_pkts(q.h3s.conn)),
        got_pkts(raw(h, a)) == rx_pkts(q.h3s.conn),
        sents(a) == sent_log(q),
        d.len() >= 21,
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.v_reset_matches(d.skip(d.len() - 16)),
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        exists|to: Addr| #[trigger] is_held_to(h, a, d, to),
{
    let (v, t) = (q.h3s.conn, d.skip(d.len() - 16));
    let (i, j, s, c) = quic::rfc_tokens::lemma_held_given(v, t);
    let l = quic::rfc_tokens::whole_log(v);
    assert(l == v.rx_log.drop_last());
    assert(held_at(v, t, i, j, s, c)) by {
        assert forall|k: int, m: int| 0 <= k < v.rx_log.len() - 1 && 0 <= m < v.rx_log[k].p.frames.len() implies quic::conn::frame_retires_below(
            #[trigger] v.rx_log[k].p.frames[m], s) by {
            assert(l[k] == v.rx_log[k]);
        }
    }
    lemma_held_at_acts(h, a, q, d);
}

/// So they do if its logs show the token as one that was to take (`rfc_resets::held_at`).
#[verifier::spinoff_prover]
pub proof fn lemma_held_at_acts(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, d: Seq<u8>)
    requires
        bare(frames_in(h, a)) == plain_frames(rx_pkts(q.h3s.conn)),
        got_pkts(raw(h, a)) == rx_pkts(q.h3s.conn),
        sents(a) == sent_log(q),
        d.len() >= 21,
        exists|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] held_at(q.h3s.conn, d.skip(d.len() - 16), i, j, s, c),
    ensures
        exists|to: Addr| #[trigger] is_held_to(h, a, d, to),
{
    let (v, t, fs) = (q.h3s.conn, d.skip(d.len() - 16), frames_in(h, a));
    let (ps, out) = (rx_pkts(v), v.out_log);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let (i, j, s, c) = choose|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] held_at(v, t, i, j, s, c);
    assert(ps[i] == v.rx_log[i].p);
    let g = quictls::drawn::lemma_frame_in(ps, i, j);
    assert(bare(fs)[g] == fs[g].f);
    lemma_out_log(h, a, out);
    assert(!retired_by_end(h, a, s)) by {
        let f = SpecFrame::RetireConnectionId(s);
        if times_in(frames_out(h, a), f) > 0 {
            let k = lemma_times_in(frames_out(h, a), f);
            assert(bare(frames_out(h, a))[k] == f);
            assert(false);
        }
        if exists|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Opened && told_below(h, a.take(n), s) {
            let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Opened && told_below(h, a.take(n), s);
            let early = frames_in(h, a.take(n));
            let k = choose|k: int| 0 <= k < early.len() && ((#[trigger] early[k]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. }
                && s < retire_prior_to);
            lemma_in_raw(h, a.take(n));
            assert(raw(h, a.take(n)) =~= raw(h, a).take(n));
            assert(raw(h, a)[n] == raw1(h, a[n]));
            lemma_got_before(raw(h, a), n);
            let p = got_pkts(raw(h, a).take(n));
            assert(bare(early)[k] == early[k].f);
            let (i2, j2) = lemma_plain_from(p, k);
            assert(p[i2] == ps[i2]);
            assert(v.rx_log[i2].p == ps[i2]);
            assert(quic::conn::frame_retires_below(v.rx_log[i2].p.frames[j2], s));
            assert(false);
        }
    }
    let x = choose|x: int| 0 <= x < out.len() && (#[trigger] out[x]).packets.len() > 0 && out[x].packets[0].dcid == c;
    assert(sent_log(q)[x] == out[x].packets);
    let n = lemma_sent_act(a, x);
    let to = ev_peer(h[a[n]->Sent_at]);
    assert(sent_with(h, a[n], c, to));
    assert(is_held_to(h, a, d, to));
}

/// So they do before the `Reset` that ends them.
proof fn lemma_reset_right(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, q: SpecQuicServer)
    requires
        l.acts == a.push(Act::Reset { at: n }),
        told_by(h, cfg.chains, l, q.log),
        pkts_told(q),
        sents(l.acts) == sent_log(q),
        0 <= n < h.len() && h[n] is Recv,
        ev_data(h[n]).len() >= 21,
        token_held(q.h3s.conn, ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int)),
    ensures
        reset_told(q.h3s.conn, ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int)) ==> reset_ok(h, a, n),
        !reset_told(q.h3s.conn, ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int)) ==> exists|to: Addr|
            #[trigger] is_held_to(h, a, ev_data(h[n]), to),
{
    let b = l.acts;
    assert(b.drop_last() =~= a);
    assert(frames_in(h, b) =~= frames_in(h, a));
    lemma_in_log(h, cfg.chains, l, q.log);
    reveal(pkts_told);
    quictls::api_spec::qs_credit::lemma_rx_plain(q.h3s.conn.rx_log);
    let d = ev_data(h[n]);
    let t = d.subrange(d.len() - 16, d.len() as int);
    if reset_told(q.h3s.conn, t) {
        lemma_token_acts(h, a, q, d);
    } else {
        assert(t =~= d.skip(d.len() - 16));
        reveal(told_by);
        crate::credit::lemma_pkts_norm(raw(h, b));
        crate::credit::lemma_pkts_norm(q.log);
        assert(raw(h, a) =~= raw(h, b).drop_last());
        assert(got_pkts(raw(h, a)) == got_pkts(raw(h, b)));
        lemma_held_at_acts(h, a, q, d);
    }
}

// =====================================================================================================================
// The turn
// =====================================================================================================================

/// A life there was when the turn began had the turn's clock read last.
proof fn lemma_turn_tick(h: Seq<Ev>, l: Life, c: int)
    requires
        ticks_ok(h, l),
        !over(l),
        born(l) < c < h.len(),
        h[c] is Clock,
        forall|i: int| c < i < h.len() ==> !(#[trigger] h[i] is Clock),
    ensures
        last_tick(l.acts) == Some(c),
{
    let a = l.acts;
    assert(ticked(l, c));
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: c });
    crate::came::lemma_tick_last(a);
    let t = last_tick(a)->0;
    let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t }) && forall|m: int| k < m < a.len() ==> !(
    #[trigger] a[m] is Tick);
    assert(a[k] is Tick && a[i] is Tick);
    if k != i {
        assert(i < k);
        assert(c < t);
        assert(h[t] is Clock);
    }
}

/// The datagram that comes in the turn that drew `h0[r]`, for a life begun before it.
proof fn lemma_reset_turn(h: Seq<Ev>, h0: Seq<Ev>, h1: Seq<Ev>, l: Life, a: Seq<Act>, r: int)
    requires
        h1.is_prefix_of(h),
        h1 == h0.push(h1.last()),
        h1.last() is Recv,
        crate::came::turn_at(h0, r),
        l.acts == a.push(Act::Reset { at: h0.len() as int }),
        ticks_ok(h1, l),
        0 <= born(l) < h0.len(),
        h0[born(l)] is Recv,
    ensures
        this_turns(h, a, h0.len() as int),
{
    let (n, c) = (h0.len() as int, r - 1);
    assert(h1[c] == h0[c] && h1[n] == h1.last());
    assert(born(l) < c);
    assert forall|i: int| c < i < h1.len() implies !(#[trigger] h1[i] is Clock) by {
        if i < n {
            assert(h1[i] == h0[i]);
        }
    }
    assert(l.acts.last() is Reset);
    lemma_turn_tick(h1, l, c);
    assert(l.acts.drop_last() =~= a);
    crate::came::lemma_tick_at(h1, c, n);
    crate::came::lemma_tick_same(h1, h, n);
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// Where the datagram that unit `u` takes up stands: the next event, or for a `Told` the one the history ends in.
pub open spec fn taken_at(old: SpecServer, u: Unit) -> int {
    if u is Told { old.hist.len() - 1 } else { old.hist.len() as int }
}

/// What a reset leaves to say of its connection, `p` before and `q` after: the token is one to take; or it was closing, and its logs stay; or
/// it was open, a packet of the datagram closed it first, and its record says why.
spec fn reset_why(p: SpecQuicServer, q: SpecQuicServer, d: Seq<u8>) -> bool {
    &&& !(q.h3s.conn.v_phase_spec() is Open)
    &&& p.h3s.conn.v_phase_spec() is Closing ==> q.h3s.conn.rx_log == p.h3s.conn.rx_log && sent_log(q) == sent_log(p)
    &&& reset_told(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) || p.h3s.conn.v_phase_spec() is Closing || (reasoned_by((false, false), q)
        && (q.h3s.conn.v_close_spec() matches Some((app, _, _)) && !app))
}

/// The unit that took a datagram up and left the open connection of slot `c` reset: the datagram went to that connection, or it was told
/// of it, and the token at its end is one to take.
#[verifier::spinoff_prover]
proof fn lemma_unit_reset(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !(u is Transmit || u is Observe),
        taken_up(old, u, new) is Some,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        reset_now(Some(old.slots[c].q), new.slots[c].q, taken_up(old, u, new)->Some_0.1),
        conns_fine(old, u),
    ensures
        ({
            let n = taken_at(old, u);
            let d = ev_data(new.hist[n]);
            &&& 0 <= n < new.hist.len() && new.hist[n] is Recv
            &&& taken_up(old, u, new)->Some_0.0 == n
            &&& u is Datagram ==> u->Datagram_d == d && new.hist == old.hist.push(new.hist.last())
                && (shell_route(old, d, u->Datagram_from) == SpecRoute::Existing(c) || shell_route(old, d, u->Datagram_from) == SpecRoute::Reset(c))
            &&& u is Told ==> u->Told_c == c && new.hist == old.hist
            &&& u is Datagram || u is Told
            &&& d.len() >= 21 && token_held(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int))
        }),
        reset_why(old.slots[c].q, new.slots[c].q, ev_data(new.hist[taken_at(old, u)])),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(p != q);
    assert(u is Datagram || u is Told ==> quic::api::conn::conn_inv(p.h3s.conn)) by {
        reveal(conns_fine);
    }
    if u is Told {
        let (e, d, from, now) = (u->Told_c, u->Told_d, u->Told_from, u->Told_now);
        assert(crate::told_token::told_step(old, e, d, from, now, new));
        assert(e == c);
        lemma_reset_on(old.slots[c], d, from, now, q);
    } else {
        assert(u is Datagram);
        lemma_unit_dgram(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new, c);
    }
}

/// So it is of the connection that took the datagram up itself.
#[verifier::spinoff_prover]
proof fn lemma_unit_dgram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        reset_now(Some(old.slots[c].q), new.slots[c].q, d),
        old.slots[c].q != new.slots[c].q,
        quic::api::conn::conn_inv(old.slots[c].q.h3s.conn),
        new.hist.len() > old.hist.len(),
        new.hist[old.hist.len() as int] is Recv,
        ev_data(new.hist[old.hist.len() as int]) == d,
    ensures
        new.hist == old.hist.push(new.hist.last()),
        shell_route(old, d, from) == SpecRoute::Existing(c) || shell_route(old, d, from) == SpecRoute::Reset(c),
        d.len() >= 21 && token_held(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)),
        reset_why(old.slots[c].q, new.slots[c].q, d),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let e = Ev::Recv { now, from, bytes: d };
    match shell_route(old, d, from) {
        SpecRoute::Existing(b) => {
            assert(b == c);
            assert(new.hist.last() == e);
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_unit_existing(p, d, path, now, rnd, q, ev);
        },
        SpecRoute::Reset(b) => {
            assert(b == c);
            assert(new.hist.last() == e);
            assert(d.len() >= 21);
            lemma_unit_tabled(old.slots[c], p, d, from, now, q);
        },
        _ => {
            assert(false);
        },
    }
}

/// So it is where the datagram's ID led to the connection.
proof fn lemma_unit_existing(p: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(p, d, path, now, rnd, q, ev),
        reset_now(Some(p), q, d),
        quic::api::conn::conn_inv(p.h3s.conn),
    ensures
        d.len() >= 21 && token_held(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)),
        reset_why(p, q, d),
{
    lemma_unit_received(p, d, path, now, rnd, q, ev);
    if p.h3s.conn.v_phase_spec() is Closing {
        lemma_receive_drained(p, d, path, now, rnd, q, ev);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(p.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
        assert(q.h3s.conn.v_out_log() == p.h3s.conn.v_out_log());
    }
}

/// And where the token alone did, or the connection was told of it: taken on the path of its address. The connection was open and reads
/// nothing, or its logs stay.
#[verifier::spinoff_prover]
proof fn lemma_reset_on(s: SpecSlot, d: Seq<u8>, from: Addr, now: u64, q: SpecQuicServer)
    requires
        d.len() >= 21,
        reset_now(Some(s.q), q, d),
        quic::api::conn::conn_inv(s.q.h3s.conn),
        exists|ev: Seq<AppEvent>| #[trigger] qs_reset_step(s.q, d.subrange(d.len() - 16, d.len() as int), now, q, ev)
            && reset_on_path(s, from, d.subrange(d.len() - 16, d.len() as int), now, q, ev),
    ensures
        d.len() >= 21 && token_held(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)),
        reset_why(s.q, q, d),
{
    let p = s.q;
    let tail = d.subrange(d.len() - 16, d.len() as int);
    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev) && reset_on_path(s, from, tail, now, q, ev);
    lemma_reset_drained(p, tail, now, q, ev);
    let path = choose|path: PathId| #[trigger] s.addrs.contains_key(path) && s.addrs[path] == from && quictls::api::qs_reset_at(p, tail, path, now, q, ev);
    quictls::resets::lemma_reset_heard_on(p, tail, path, now, q, ev);
    if p.h3s.conn.v_phase_spec() is Open && p.h3s.conn.v_reset_matches_on(tail, path) {
        quictls::resets::lemma_reset_quiet(p, tail, path, now, q, ev);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(p.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
}

/// A `Reset` among what a unit's end says of a connection is all of it.
pub proof fn lemma_said_reset(p: Option<SpecQuicServer>, q: SpecQuicServer, a: Seq<Act>, at: Option<(int, Seq<u8>)>, i: int)
    requires
        0 <= i < said_acts(p, q, a, at).len(),
        said_acts(p, q, a, at)[i] is Reset,
    ensures
        i == 0,
        at is Some && reset_now(p, q, at->Some_0.1),
        said_acts(p, q, a, at) == seq![Act::Reset { at: at->Some_0.0 }],
{
    lemma_reads_kind(read_now(q), a, all_ids());
    lemma_reads_kind(read_last(p, q), a, all_ids());
    lemma_replies_kind(q, a, all_ids());
}

/// What life `j` said at the unit's end, after the acts it had.
pub proof fn lemma_said_of(old: SpecServer, u: Unit, new: SpecServer, m: World, j: int)
    requires
        0 <= j < m.ls.len(),
    ensures
        said_next(old, u, new, m).ls.len() == m.ls.len(),
        !led(m, j) ==> said_next(old, u, new, m).ls[j] == m.ls[j],
        led(m, j) ==> m.who.contains_key(leader(m, j)) && m.who[leader(m, j)] == j && said_next(old, u, new, m).ls[j].acts == m.ls[j].acts + said_acts(
            conn_in(old, leader(m, j)), new.slots[leader(m, j)].q, m.ls[j].acts, taken_up(old, u, new)),
{
}

proof fn lemma_one_more(z: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, x: Act, i: int)
    requires
        z == b + xs,
        xs == seq![x],
        i == b.len(),
    ensures
        z == z.take(i).push(x),
{
    assert(z.take(i) =~= b);
    assert(z =~= b.push(x));
}

/// A `Reset` that the end of a unit added.
proof fn lemma_ended_reset(old: SpecServer, u: Unit, new: SpecServer, m: World, j: int, i: int) -> (c: ConnId)
    requires
        0 <= j < m.ls.len(),
        m.ls[j].acts.len() <= i < said_next(old, u, new, m).ls[j].acts.len(),
        said_next(old, u, new, m).ls[j].acts[i] is Reset,
    ensures
        m.who.contains_key(c) && m.who[c] == j,
        taken_up(old, u, new) is Some,
        reset_now(conn_in(old, c), new.slots[c].q, taken_up(old, u, new)->Some_0.1),
        said_next(old, u, new, m).ls[j].acts == said_next(old, u, new, m).ls[j].acts.take(i).push(Act::Reset { at: taken_up(old, u, new)->Some_0.0 }),
{
    lemma_said_of(old, u, new, m, j);
    assert(led(m, j));
    let (c, b, z) = (leader(m, j), m.ls[j].acts, said_next(old, u, new, m).ls[j].acts);
    let (p, q, at) = (conn_in(old, c), new.slots[c].q, taken_up(old, u, new));
    lemma_said_reset(p, q, b, at, i - b.len());
    lemma_one_more(z, b, said_acts(p, q, b, at), Act::Reset { at: at->Some_0.0 }, i);
    c
}

/// What a unit did to the connections is no `Reset`.
proof fn lemma_moved_none(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < moved_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < moved_next(old, u, new, w).ls[j].acts.len(),
    ensures
        !(moved_next(old, u, new, w).ls[j].acts[i] is Reset),
{
    crate::h3_run::lemma_moved_unsaid(old, u, new, w);
    let b = moved_next(old, u, new, w).ls[j].acts;
    assert(crate::h3_run::unsaid(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, b));
    assert(!is_said(b[i]));
}

/// A `Reset` that a unit added is the last act of a life that a slot leads.
#[verifier::spinoff_prover]
pub proof fn lemma_added_reset(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int) -> (c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < acts_next(old, u, new, w).ls[j].acts.len(),
        acts_next(old, u, new, w).ls[j].acts[i] is Reset,
    ensures
        !(u is Transmit || u is Observe),
        moved_next(old, u, new, w).who.contains_key(c) && moved_next(old, u, new, w).who[c] == j,
        taken_up(old, u, new) is Some,
        reset_now(conn_in(old, c), new.slots[c].q, taken_up(old, u, new)->Some_0.1),
        acts_next(old, u, new, w).ls[j].acts == acts_next(old, u, new, w).ls[j].acts.take(i).push(Act::Reset { at: taken_up(old, u, new)->Some_0.0 }),
{
    let m = moved_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    assert(said_on(m.ls[j], acts_next(old, u, new, w).ls[j]));
    if i < m.ls[j].acts.len() {
        lemma_moved_none(old, u, new, w, j, i);
    }
    assert(!(u is Transmit || u is Observe));
    assert(acts_next(old, u, new, w) == said_next(old, u, new, m)) by {
        reveal(acts_next);
    }
    lemma_ended_reset(old, u, new, m, j, i)
}

/// And it is by the unit's datagram, which went to that slot.
#[verifier::spinoff_prover]
proof fn lemma_new_reset(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int) -> (c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        unit_turn(old, u),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < acts_next(old, u, new, w).ls[j].acts.len(),
        acts_next(old, u, new, w).ls[j].acts[i] is Reset,
        forall|x: ConnId| #[trigger] moved_next(old, u, new, w).who.contains_key(x) ==> new.slots.contains_key(x),
        conns_fine(old, u),
    ensures
        ({
            let (w2, n) = (acts_next(old, u, new, w), taken_at(old, u));
            let d = ev_data(new.hist[n]);
            &&& reset_to(old, u, w, c, j)
            &&& w2.who.contains_key(c) && w2.who[c] == j
            &&& w2.ls[j].acts == w2.ls[j].acts.take(i).push(Act::Reset { at: n })
            &&& u is Datagram ==> (w2.owner.contains_key(n) ==> w2.owner[n] == j) && new.hist == old.hist.push(new.hist.last())
            &&& u is Told ==> new.hist == old.hist
            &&& u is Datagram || u is Told
            &&& 0 <= n < new.hist.len() && new.hist[n] is Recv
            &&& d.len() >= 21 && token_held(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int))
            &&& old.slots.contains_key(c) && reset_why(old.slots[c].q, new.slots[c].q, d)
        }),
{
    let c = lemma_added_reset(old, u, new, w, j, i);
    assert(old.slots.contains_key(c));
    lemma_unit_reset(old, u, new, c);
    lemma_moved(old, u, new, w);
    assert(w.who.dom().contains(c));
    reveal(moved_next);
    c
}

/// The unit's datagram went to slot `c`, which leads life `j`.
spec fn reset_to(old: SpecServer, u: Unit, w: World, c: ConnId, j: int) -> bool {
    &&& w.who.contains_key(c) && w.who[c] == j
    &&& u is Datagram && (shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Existing(c) || shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Reset(c))
        || u is Told && u->Told_c == c
}

pub proof fn lemma_prefixed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.is_prefix_of(h),
        run[0].hist == seq![Ev::Start { cfg }],
{
    crate::taken::lemma_prefix(h, cfg, run, units, k);
}

/// The life of slot `c` is what its connection's logs say.
proof fn lemma_slot_acts(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        sends_told(s, w),
        crate::why_run::all_led(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
    ensures
        life_like(h, s, w.ls[w.who[c]], s.slots[c].q),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(ticks_ok(s.hist, l) && !over(l));
    assert(sents(l.acts) == sent_log(q));
    assert(slot_told(s.hist, s.cfg, l, q) && life_told(s.hist, s.cfg, l)) by {
        reveal(heard_ok);
    }
    assert(crate::why_run::led_ok(l, q)) by {
        reveal(crate::why_run::all_led);
    }
    assert(l.acts =~= l.acts.take(l.acts.len() as int));
    lemma_told_idle(s.hist, h, s.cfg.chains, l, l, q.log);
    assert(s.hist[born(l)] is Recv && 0 <= born(l) < s.hist.len() && l.acts.len() > 0 && takes(l.acts[0], born(l))) by {
        reveal(crate::came::all_came);
        assert(crate::came::came(s.hist, s.cfg, l, l.acts.take(0), l.acts[0]));
    }
    reveal(life_like);
}

/// The acts of `l` are the logs of `q`, at view `s`.
#[verifier::opaque]
pub open spec fn life_like(h: Seq<Ev>, s: SpecServer, l: Life, q: SpecQuicServer) -> bool {
    &&& told_by(h, s.cfg.chains, l, q.log)
    &&& pkts_told(q)
    &&& sents(l.acts) == sent_log(q)
    &&& ticks_ok(s.hist, l) && !over(l)
    &&& s.hist[born(l)] is Recv
    &&& 0 <= born(l) < s.hist.len()
    &&& l.acts.len() > 0 && takes(l.acts[0], born(l))
}

proof fn lemma_view_sends(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        led_at(run, units, k),
    ensures
        sends_told(run[k], led_of(run, units, k).0),
{
    reveal(led_at);
}

pub proof fn lemma_view_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        life_like(h, run[k], led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
{
    hide(server_ok_run);
    lemma_prefixed(h, cfg, run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    lemma_view_sends(run, units, k);
    lemma_slot_acts(h, run[k], led_of(run, units, k).0, c);
}

/// When the datagram of unit `k` came.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.len() > 0,
    ensures
        crate::came::turn_at(run[k].hist, place_of(run, units, k).0),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    lemma_prefixed(h, cfg, run, units, k);
    lemma_prefixed(h, cfg, run, units, 0);
    assert(h[0] == run[0].hist[0]);
    assert(run[k].hist[0] == h[0]);
    crate::came::lemma_turn_at(run[k].hist, units[k], place_of(run, units, k));
}

/// Where a `Reset` that unit `k` added stands, and why it is there.
spec fn reset_added(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, i: int) -> bool {
    let n = taken_at(old, u);
    let d = ev_data(new.hist[n]);
    &&& reset_to(old, u, w, c, j)
    &&& w2.who.contains_key(c) && w2.who[c] == j
    &&& w2.ls[j].acts == w2.ls[j].acts.take(i).push(Act::Reset { at: n })
    &&& u is Datagram ==> (w2.owner.contains_key(n) ==> w2.owner[n] == j) && new.hist == old.hist.push(new.hist.last())
    &&& u is Told ==> new.hist == old.hist
    &&& u is Datagram || u is Told
    &&& 0 <= n < new.hist.len() && new.hist[n] is Recv
    &&& d.len() >= 21 && token_held(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int))
    &&& old.slots.contains_key(c) && reset_why(old.slots[c].q, new.slots[c].q, d)
    // a life there was before
    &&& j < w.ls.len() && w2.ls[j].acts[0] == w.ls[j].acts[0]
    &&& born(w2.ls[j]) == born(w.ls[j])
}

/// The same over the ledger's step.
#[verifier::spinoff_prover]
proof fn lemma_led_reset(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int, i: int) -> (c: ConnId)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        unit_turn(old, u),
        world_ok(new, led_next(old, u, new, p, r).0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        0 <= j < led_next(old, u, new, p, r).0.ls.len(),
        (if j < r.0.ls.len() { r.0.ls[j].acts.len() } else { 0 }) <= i < led_next(old, u, new, p, r).0.ls[j].acts.len(),
        led_next(old, u, new, p, r).0.ls[j].acts[i] is Reset,
        conns_fine(old, u),
    ensures
        reset_added(old, u, new, r.0, led_next(old, u, new, p, r).0, c, j, i),
{
    let (w, w2, z) = (r.0, led_next(old, u, new, p, r).0, acts_next(old, u, new, r.0));
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner && z.ls[j].acts == w2.ls[j].acts) by {
        reveal(led_next);
    }
    lemma_moved(old, u, new, w);
    assert forall|x: ConnId| #[trigger] moved_next(old, u, new, w).who.contains_key(x) implies new.slots.contains_key(x) by {
        assert(w2.who.dom().contains(x));
    }
    let c = lemma_new_reset(old, u, new, w, j, i);
    let l = w2.ls[j];
    assert(w.who.contains_key(c));
    assert(ticks_ok(old.hist, w.ls[j]) && life_grows(w.ls[j], l));
    assert(l.acts.take(w.ls[j].acts.len() as int)[0] == l.acts[0]);
    c
}

/// What the new view says of the life that a `Reset` ended: the token is one to take, or was held.
proof fn lemma_added_right(h: Seq<Ev>, h0: Seq<Ev>, new: SpecServer, w2: World, c: ConnId, j: int, i: int, r: int)
    requires
        w2.ls[j].acts == w2.ls[j].acts.take(i).push(Act::Reset { at: h0.len() as int }),
        h0.is_prefix_of(new.hist),
        h0.len() < new.hist.len(),
        new.hist == h0.push(new.hist.last()),
        new.hist.last() is Recv,
        ev_data(new.hist[h0.len() as int]).len() >= 21,
        token_held(new.slots[c].q.h3s.conn, ev_data(new.hist[h0.len() as int]).subrange(ev_data(new.hist[h0.len() as int]).len() - 16,
            ev_data(new.hist[h0.len() as int]).len() as int)),
        0 <= born(w2.ls[j]) < h0.len(),
        life_like(h, new, w2.ls[j], new.slots[c].q),
        crate::came::turn_at(h0, r),
        new.hist.is_prefix_of(h),
        0 <= i < w2.ls[j].acts.len(),
    ensures
        ({
            let (a, n) = (w2.ls[j].acts.take(i), h0.len() as int);
            let d = ev_data(h[n]);
            &&& w2.ls[j].acts[i] == (Act::Reset { at: n })
            &&& d == ev_data(new.hist[n]) && 0 <= n < new.hist.len() && h[n] is Recv
            &&& this_turns(h, a, n)
            &&& reset_told(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) ==> reset_ok(h, a, n)
            &&& !reset_told(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) ==> exists|to: Addr| #[trigger] is_held_to(h, a, d, to)
        }),
{
    reveal(life_like);
    let (l, n) = (w2.ls[j], h0.len() as int);
    let a = l.acts.take(i);
    assert(a.len() == i);
    assert(l.acts[i] == a.push(Act::Reset { at: n })[i]);
    assert(h[n] == new.hist[n]);
    assert(new.hist[born(l)] == h0[born(l)]);
    lemma_reset_right(h, new.cfg, l, a, n, new.slots[c].q);
    lemma_reset_turn(h, h0, new.hist, l, a, r);
    assert(h[n] is Recv);
    assert(this_turns(h, a, n));
    let d = ev_data(h[n]);
    assert(reset_told(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) ==> reset_ok(h, a, n));
    assert(!reset_told(new.slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) ==> exists|to: Addr| #[trigger] is_held_to(h, a, d, to));
}

/// The datagram of unit `k`, as the turn that took it up found the history: itself for a `Datagram`, and for a `Told` the unit it follows.
proof fn lemma_taken_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> (r: (Seq<Ev>, int))
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram || units[k] is Told,
        run[k + 1].hist.len() > 0,
        units[k] is Datagram ==> run[k + 1].hist == run[k].hist.push(run[k + 1].hist.last()),
        units[k] is Told ==> run[k + 1].hist == run[k].hist,
    ensures
        r.0.len() == taken_at(run[k], units[k]),
        run[k + 1].hist == r.0.push(run[k + 1].hist.last()),
        crate::came::turn_at(r.0, r.1),
{
    let d = if units[k] is Told {
        crate::told_clean::lemma_told_unit_at(h, cfg, run, units, k)
    } else {
        k
    };
    let h0 = run[d].hist;
    lemma_run_view(h, cfg, run, units, d);
    assert(h0.len() > 0) by {
        lemma_run_view(h, cfg, run, units, 0);
        assert(run[d].hist.len() >= run[0].hist.len()) by {
            crate::told_clean::lemma_hist_len(h, cfg, run, units, d);
        }
    }
    lemma_run_turn(h, cfg, run, units, d);
    if !(units[k] is Told) {
        assert(run[k].hist =~= h0);
    } else {
        let x = run[k + 1].hist;
        assert(x =~= h0.push(x.last()));
    }
    (h0, place_of(run, units, d).0)
}

/// An act another life had before the unit does not take that datagram.
#[verifier::spinoff_prover]
proof fn lemma_old_takes_not(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int, y: int, m: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
        0 <= y < led_of(run, units, k + 1).0.ls.len(),
        0 <= m < led_of(run, units, k + 1).0.ls[y].acts.len(),
        y != j,
        y < led_of(run, units, k).0.ls.len() && m < led_of(run, units, k).0.ls[y].acts.len(),
    ensures
        !takes(led_of(run, units, k + 1).0.ls[y].acts[m], taken_at(run[k], units[k])),
{
    lemma_run_step(h, cfg, run, units, k);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u) = (run[k], units[k]);
    let (w, w2) = (r.0, r2.0);
    assert(life_grows(w.ls[y], w2.ls[y]));
    assert(w2.ls[y].acts.take(w.ls[y].acts.len() as int)[m] == w.ls[y].acts[m]);
    assert(owns(old.hist, w.owner, w.ls[y], y));
    if u is Told {
        crate::told_clean::lemma_told_clean(h, cfg, run, units, k);
        reveal(crate::told_clean::clean);
    }
}

/// An act the unit added to another life does not take that datagram (apart from `lemma_new_apart` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_fresh_takes_not(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int, y: int, m: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
        0 <= y < led_of(run, units, k + 1).0.ls.len(),
        0 <= m < led_of(run, units, k + 1).0.ls[y].acts.len(),
        y != j,
        !(y < led_of(run, units, k).0.ls.len() && m < led_of(run, units, k).0.ls[y].acts.len()),
    ensures
        !takes(led_of(run, units, k + 1).0.ls[y].acts[m], taken_at(run[k], units[k])),
{
    lemma_run_step(h, cfg, run, units, k);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, p) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    let (w, w2) = (r.0, r2.0);
    let at = taken_at(old, u);
    if takes(w2.ls[y].acts[m], at) {
        assert(r2 == led_next(old, u, new, p, r));
        let c = lemma_led_reset(old, u, new, p, r, j, i);
        if w2.ls[y].acts[m] is Reset {
            let c2 = lemma_led_reset(old, u, new, p, r, y, m);
            assert(c2 == c);
        } else {
            let z = acts_next(old, u, new, w);
            assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner && z.ls[y].acts == w2.ls[y].acts) by {
                reveal(led_next);
            }
            crate::told_clean::lemma_new_takes(old, u, new, w, y, m, at);
            assert(owns(new.hist, w2.owner, w2.ls[y], y));
        }
    }
}

/// No other life took it.
#[verifier::spinoff_prover]
proof fn lemma_others_not_take(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
    ensures
        others_leave(led_of(run, units, k + 1).0, j, taken_at(run[k], units[k])),
{
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (w, w2) = (r.0, r2.0);
    let at = taken_at(run[k], units[k]);
    assert forall|y: int, m: int| 0 <= y < w2.ls.len() && 0 <= m < w2.ls[y].acts.len() && y != j implies !#[trigger] takes(w2.ls[y].acts[m], at) by {
        if y < w.ls.len() && m < w.ls[y].acts.len() {
            lemma_old_takes_not(h, cfg, run, units, k, j, i, y, m);
        } else {
            lemma_fresh_takes_not(h, cfg, run, units, k, j, i, y, m);
        }
    }
}

/// No other life that owns that datagram holds one back.
#[verifier::spinoff_prover]
proof fn lemma_others_unstashed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int, c: ConnId)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        reset_added(run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0, c, j, i),
    ensures
        none_kept(run[k + 1], led_of(run, units, k + 1).0, j, taken_at(run[k], units[k])),
{
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, p) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    let (w, w2) = (r.0, r2.0);
    lemma_run_step(h, cfg, run, units, k);
    assert(r2 == led_next(old, u, new, p, r));
    let at = taken_at(old, u);
    assert forall|x: ConnId| #[trigger] w2.who.contains_key(x) && w2.who[x] != j && w2.owner.contains_key(at) && w2.owner[at] == w2.who[x]
        implies new.slots[x].q.stash is None by {
        assert(u is Told);
        crate::attributed::lemma_owner_back(old, u, new, p, r, at);
        lemma_moved(old, u, new, w);
        reveal(moved_next);
        reveal(crate::told_clean::clean);
        crate::told_clean::lemma_told_clean(h, cfg, run, units, k);
        crate::told_clean::lemma_led_same(old, u, new, p, r);
        assert(w.who.contains_key(x) && w.who[x] == w2.who[x]);
        assert(x != c);
        assert(new.slots[x] == old.slots[x]) by {
            assert(w.who.dom().contains(x));
        }
    }
}

/// The datagram of a `Reset` just added is apart.
#[verifier::spinoff_prover]
proof fn lemma_new_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
    ensures
        apart(run[k + 1], led_of(run, units, k + 1).0, j, taken_at(run[k], units[k])),
{
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, p) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    let (w, w2) = (r.0, r2.0);
    lemma_run_step(h, cfg, run, units, k);
    assert(r2 == led_next(old, u, new, p, r));
    let c = lemma_led_reset(old, u, new, p, r, j, i);
    let at = taken_at(old, u);
    let z = acts_next(old, u, new, w);
    crate::told_clean::lemma_led_same(old, u, new, p, r);
    if u is Told {
        crate::told_clean::lemma_told_clean(h, cfg, run, units, k);
    }
    lemma_others_not_take(h, cfg, run, units, k, j, i);
    lemma_others_unstashed(h, cfg, run, units, k, j, i, c);
    lemma_apart_intro(new, w2, j, at);
}

proof fn lemma_apart_intro(s: SpecServer, w: World, j: int, at: int)
    requires
        others_leave(w, j, at),
        none_kept(s, w, j, at),
    ensures
        apart(s, w, j, at),
{
    hide(others_leave);
    hide(none_kept);
    reveal(apart);
}

/// The datagram of a `Reset` just added is apart.
#[verifier::spinoff_prover]
proof fn lemma_new_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            reset_shut_beside(h, cfg, ls[j], whole(run, units, ls)[j], a.push(Act::Reset { at: n }), a.len() as int, n)
        }),
{
    reveal(reset_why);
    let j = led_of(run, units, k).0.who[c];
    assert(a.push(Act::Reset { at: n }).take(a.len() as int) =~= a);
    if run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing {
        crate::over_why::lemma_closing_drained(h, cfg, run, units, ls, k, c, a, n);
        if done_full(h, cfg, whole(run, units, ls)[j], whole_of(run, units, k)[j]) {
            lemma_reset_placed(h, cfg, run, units, ls, k, c, a, n);
        } else {
            lemma_reset_moves(h, cfg, run, units, ls, k, c, a);
        }
    } else {
        crate::over_why::lemma_drained_end(h, cfg, run, units, ls, k + 1, c, a, n);
        let x = run[k + 1].slots[c].q.h3s.conn.v_close_spec()->Some_0.1;
        assert(a.take(a.len() as int) =~= a);
        assert(close_known(h, cfg, ls[j], a.take(a.len() as int), PacketKind::OneRtt, false, x));
        assert(said_from(h, cfg, ls[j], whole(run, units, ls)[j], a, a.len() as int));
    }
}

/// Where a closing connection's reason is in the whole life too.
#[verifier::spinoff_prover]
proof fn lemma_reset_moves(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, a: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.is_prefix_of(a),
        ({
            let j = led_of(run, units, k).0.who[c];
            let v = led_of(run, units, k).0.ls[j].acts;
            let (mm, wa) = (whole(run, units, ls)[j], whole_of(run, units, k)[j]);
            !works_on(a, v.len() as int) && exists|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, ls[j], v, mm, wa, s, app, x)
        }),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            said_from(h, cfg, ls[j], whole(run, units, ls)[j], a, led_of(run, units, k).0.ls[j].acts.len() as int)
        }),
{
    hide(led_of);
    hide(whole_of);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (v, mm, wa) = (w.ls[j].acts, whole(run, units, ls)[j], whole_of(run, units, k)[j]);
    lemma_views_world(h, cfg, run, units, ls, k);
    assert(0 <= j < w.ls.len() && j < led_of(run, units, k + 1).0.ls.len() && j < ls.len()) by {
        lemma_views_long(h, cfg, run, units, k, c);
    }
    lemma_views_acts(h, cfg, run, units, ls, k, j);
    lemma_reason_here(h, cfg, ls[j], mm, v, a, wa);
}

/// ... said of the lists alone.
proof fn lemma_reason_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, v: Seq<Act>, a: Seq<Act>, wa: Seq<Act>)
    requires
        v.is_prefix_of(a),
        !works_on(a, v.len() as int),
        exists|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, l, v, m, wa, s, app, x),
        wa.is_prefix_of(m.acts),
        strip(wa) == strip(v),
        starts(wa),
    ensures
        said_from(h, cfg, l, m, a, v.len() as int),
{
    let (s, app, x) = choose|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, l, v, m, wa, s, app, x);
    assert(a.take(v.len() as int) =~= v);
    if !app && x == INTERNAL_ERROR && !read_ground(h, cfg, l, v) {
        assert(full_moves(h, cfg, m, wa, v));
    }
    assert(close_known(h, cfg, l, a.take(v.len() as int), s, app, x));
    assert(reason_moves(h, cfg, l, m, v));
}

/// Acts that send nothing more have no datagram among them.
proof fn lemma_unsent(v: Seq<Act>, ys: Seq<Act>)
    ensures
        sents(v + ys).len() >= sents(v).len(),
        sents(v + ys).len() == sents(v).len() ==> forall|i: int| 0 <= i < ys.len() ==> !(#[trigger] ys[i] is Sent),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(v + ys =~= v);
    } else {
        lemma_unsent(v, ys.drop_last());
        assert((v + ys).drop_last() =~= v + ys.drop_last());
        assert((v + ys).last() == ys.last());
        assert forall|i: int| 0 <= i < ys.len() && sents(v + ys).len() == sents(v).len() implies !(#[trigger] ys[i] is Sent) by {
            if i < ys.len() - 1 {
                assert(ys[i] == ys.drop_last()[i]);
            }
        }
    }
}

/// Nor has a life that takes them.
proof fn lemma_put_unsent(b: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> !(#[trigger] ys[i] is Sent),
    ensures
        b.len() <= put_all(b, ys).len(),
        forall|i: int| b.len() <= i < put_all(b, ys).len() ==> !(#[trigger] put_all(b, ys)[i] is Sent),
    decreases ys.len(),
{
    if ys.len() > 0 {
        assert forall|i: int| 0 <= i < ys.drop_last().len() implies !(#[trigger] ys.drop_last()[i] is Sent) by {
            assert(ys.drop_last()[i] == ys[i]);
        }
        lemma_put_unsent(b, ys.drop_last());
        assert(!(ys.last() is Sent)) by {
            assert(ys.last() == ys[ys.len() - 1]);
        }
    }
}

/// A unit on a closing connection that leaves it not open adds no recovery act to the whole life: the `Reset` stands after what was
/// there.
#[verifier::spinoff_prover]
proof fn lemma_placed_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: Life, a: Seq<Act>, n: int)
    requires
        0 <= k < units.len(),
        world_ok(run[k + 1], led_of(run, units, k + 1).0),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k).0.who[c] < led_of(run, units, k + 1).0.ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.is_prefix_of(a),
        led_of(run, units, k + 1).0.ls[led_of(run, units, k).0.who[c]].acts == a.push(Act::Reset { at: n }),
        sents(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts) == sents(a.push(Act::Reset { at: n })),
        done_full(h, cfg, m, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        strip(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == strip(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
        whole_of(run, units, k + 1)[led_of(run, units, k).0.who[c]].is_prefix_of(m.acts),
    ensures
        exists|t: int| #[trigger] done_posn(h, cfg, m, a.push(Act::Reset { at: n }), a.len() as int, t),
{
    hide(led_of);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    crate::challenged::lemma_leader(run[k + 1], w2, c);
    let (v, wa, wn) = (w.ls[j].acts, whole_of(run, units, k)[j], whole_of(run, units, k + 1)[j]);
    assert(wn == put_all(wa, a.push(Act::Reset { at: n }).skip(v.len() as int))) by {
        reveal(crate::woven::whole_next);
    }
    lemma_placed_in(h, cfg, m, v, a, n, wa, wn);
}

/// Act `x` after `a`, which sent nothing since `v`, where the whole list `wa` of `v` shows the table full.
#[verifier::spinoff_prover]
proof fn lemma_placed_in(h: Seq<Ev>, cfg: SpecConfig, m: Life, v: Seq<Act>, a: Seq<Act>, at: int, wa: Seq<Act>, wn: Seq<Act>)
    requires
        done_full(h, cfg, m, wa),
        strip(wa) == strip(v),
        v.is_prefix_of(a),
        sents(v) == sents(a.push(Act::Reset { at })),
        wn == put_all(wa, a.push(Act::Reset { at }).skip(v.len() as int)),
        wn.is_prefix_of(m.acts),
    ensures
        exists|t: int| #[trigger] done_posn(h, cfg, m, a.push(Act::Reset { at }), a.len() as int, t),
{
    let (b, x) = (a.push(Act::Reset { at }), Act::Reset { at });
    let ys = a.skip(v.len() as int);
    assert(v + ys =~= a) by {
        assert(a.take(v.len() as int) =~= v);
    }
    assert(b.drop_last() =~= a);
    lemma_unsent(v, ys);
    assert(sents(b) == sents(a));
    lemma_put_unsent(wa, ys);
    crate::woven::lemma_put_all_strip(wa, ys);
    let wb = put_all(wa, ys);
    assert(strip(wb) == strip(a)) by {
        crate::woven::lemma_strip_cat(v, ys);
    }
    let xs = b.skip(v.len() as int);
    assert(xs.drop_last() =~= ys && xs.last() == x);
    assert(put_all(wa, xs) =~= wb.push(x));
    let t = wb.len() as int;
    assert(m.acts.take(t + 1) == wb.push(x));
    assert(m.acts.take(t) =~= wb) by {
        assert(m.acts.take(t) =~= m.acts.take(t + 1).take(t));
    }
    assert(m.acts[t] == x) by {
        assert(m.acts.take(t + 1)[t] == x);
    }
    crate::tabled_chain::lemma_done_on(h, cfg, m, wa, wb);
    assert(b.take(a.len() as int) =~= a);
    assert(done_posn(h, cfg, m, b, a.len() as int, t));
}

/// What a unit's two views say its life sent.
#[verifier::spinoff_prover]
proof fn lemma_sent_views(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
    ensures
        sents(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts) == sent_log(run[k].slots[c].q),
        sents(led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts) == sent_log(run[k + 1].slots[c].q),
{
    hide(led_of);
    crate::over_why::lemma_slot_said(h, cfg, run, units, ls, k, c);
    crate::over_why::lemma_slot_said(h, cfg, run, units, ls, k + 1, c);
    reveal(crate::over_why::slot_said);
}

/// The owners at both views of a unit.
#[verifier::spinoff_prover]
proof fn lemma_views_world(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k < units.len(),
    ensures
        world_ok(run[k], led_of(run, units, k).0),
        world_ok(run[k + 1], led_of(run, units, k + 1).0),
        server_ok_run(h, cfg, run, units),
        ls.len() == led_of(run, units, units.len() as int).0.ls.len(),
{
    hide(led_of);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_wrote_upto(h, cfg, run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k + 1);
    assert(world_ok(run[k], led_of(run, units, k).0) && world_ok(run[k + 1], led_of(run, units, k + 1).0)) by {
        reveal(led_at);
    }
    reveal(lives_are);
}

/// A connection's life is one of the view's, and of the end's.
#[verifier::spinoff_prover]
proof fn lemma_views_long(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        world_ok(run[k], led_of(run, units, k).0),
        world_ok(run[k + 1], led_of(run, units, k + 1).0),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
    ensures
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        led_of(run, units, k).0.who[c] < led_of(run, units, k + 1).0.ls.len(),
        led_of(run, units, k + 1).0.ls.len() <= led_of(run, units, units.len() as int).0.ls.len(),
{
    hide(server_ok_run);
    hide(led_of);
    let end = units.len() as int;
    crate::challenged::lemma_leader(run[k], led_of(run, units, k).0, c);
    crate::challenged::lemma_leader(run[k + 1], led_of(run, units, k + 1).0, c);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k + 1, k + 1);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k + 1, end);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, end, end);
    reveal(crate::woven::wholes);
}

/// The whole lives at both views, against the lives there and the whole lives at the end.
#[verifier::spinoff_prover]
proof fn lemma_views_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        j < led_of(run, units, k + 1).0.ls.len(),
        j < ls.len(),
    ensures
        strip(whole_of(run, units, k)[j]) == strip(led_of(run, units, k).0.ls[j].acts),
        j < whole_of(run, units, k + 1).len(),
        whole_of(run, units, k + 1)[j].is_prefix_of(whole(run, units, ls)[j].acts),
        whole_of(run, units, k)[j].is_prefix_of(whole(run, units, ls)[j].acts),
        starts(whole_of(run, units, k)[j]),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    let end = units.len() as int;
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k, k);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k + 1, k + 1);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k + 1, end);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, k, end);
    reveal(crate::woven::wholes);
}

/// Where the whole life of a closing connection shows its table full, the `Reset` that ends it stands past that place.
#[verifier::spinoff_prover]
proof fn lemma_reset_placed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, a: Seq<Act>, n: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.is_prefix_of(a),
        led_of(run, units, k + 1).0.ls[led_of(run, units, k).0.who[c]].acts == a.push(Act::Reset { at: n }),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        !(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        sent_log(run[k + 1].slots[c].q) == sent_log(run[k].slots[c].q),
        done_full(h, cfg, whole(run, units, ls)[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    ensures
        exists|t: int| #[trigger] done_posn(h, cfg, whole(run, units, ls)[led_of(run, units, k).0.who[c]], a.push(Act::Reset { at: n }), a.len() as int,
            t),
{
    hide(led_of);
    hide(whole_of);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let j = w.who[c];
    lemma_sent_views(h, cfg, run, units, ls, k, c);
    lemma_views_world(h, cfg, run, units, ls, k);
    assert(0 <= j < w.ls.len() && j < w2.ls.len() && j < ls.len()) by {
        lemma_views_long(h, cfg, run, units, k, c);
    }
    lemma_views_acts(h, cfg, run, units, ls, k, j);
    lemma_placed_unit(h, cfg, run, units, k, c, whole(run, units, ls)[j], a, n);
}

/// The life that unit `k` takes the datagram at `n` for was begun by another.
#[verifier::spinoff_prover]
proof fn lemma_born_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        units[k] is Datagram || units[k] is Told,
        n == taken_at(run[k], units[k]),
        units[k] is Datagram ==> n == run[k].hist.len(),
        units[k] is Told ==> units[k]->Told_c == c,
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            0 <= born(led_of(run, units, k).0.ls[j]) < n
        }),
{
    let (old, u, w) = (run[k], units[k], led_of(run, units, k).0);
    let j = w.who[c];
    lemma_run_told(h, cfg, run, units, k, c);
    assert(0 <= born(w.ls[j]) < old.hist.len() && w.ls[j].acts.len() > 0 && takes(w.ls[j].acts[0], born(w.ls[j]))) by {
        reveal(life_like);
    }
    if u is Told {
        crate::told_clean::lemma_told_clean(h, cfg, run, units, k);
        assert(!takes(w.ls[j].acts[0], n)) by {
            reveal(crate::told_clean::clean);
        }
    }
    lemma_added_right(h, h0, new, r2.0, c, j, i, t);
    assert(r2.0.ls[j].acts == r2.0.ls[j].acts.take(i).push(Act::Reset { at: n }));
    assert(life_grows(r.0.ls[j], r2.0.ls[j]));
    lemma_before_new(r.0.ls[j], r2.0.ls[j], i, n);
    c
}

/// A life that goes on to end in a `Reset` had what it had before it.
proof fn lemma_before_new(l: Life, l2: Life, i: int, n: int)
    requires
        life_grows(l, l2),
        l.acts.len() <= i < l2.acts.len(),
        l2.acts == l2.acts.take(i).push(Act::Reset { at: n }),
    ensures
        l.acts.is_prefix_of(l2.acts.take(i)),
{
    assert(l2.acts.take(i).take(l.acts.len() as int) =~= l2.acts.take(l.acts.len() as int));
}

#[verifier::spinoff_prover]
proof fn lemma_reset_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, i: int)
    requires
        told_run(h, cfg, run, units),
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        all_held(h, cfg, ls, whole(run, units, ls), run[k], led_of(run, units, k).0),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
    ensures
        reset_held(h, cfg, ls, whole(run, units, ls), run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
        apart(run[k + 1], led_of(run, units, k + 1).0, j, led_of(run, units, k + 1).0.ls[j].acts[i]->Reset_at),
{
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, at) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    lemma_run_step(h, cfg, run, units, k);
    lemma_run_view(h, cfg, run, units, k + 1);
    assert(r2 == led_next(old, u, new, at, r));
    let c = lemma_led_reset(old, u, new, at, r, j, i);
    lemma_run_told(h, cfg, run, units, k + 1, c);
    let (h0, t) = lemma_taken_turn(h, cfg, run, units, k);
    let n = h0.len() as int;
    lemma_born_before(h, cfg, run, units, k, c, n);
    lemma_added_held(h, h0, cfg, run, units, ls, k, c, j, i, t);
    lemma_new_apart(h, cfg, run, units, k, j, i);
}

/// The `Reset` that unit `k` added is held: the token was one to take, or the connection had ended and held it.
#[verifier::spinoff_prover]
proof fn lemma_added_held(h: Seq<Ev>, h0: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int,
    i: int, r: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        led_of(run, units, k + 1).0.who[c] == j,
        life_grows(led_of(run, units, k).0.ls[j], led_of(run, units, k + 1).0.ls[j]),
        led_of(run, units, k).0.ls[j].acts.len() <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts == led_of(run, units, k + 1).0.ls[j].acts.take(i).push(Act::Reset { at: h0.len() as int }),
        h0.is_prefix_of(run[k + 1].hist),
        h0.len() < run[k + 1].hist.len(),
        run[k + 1].hist == h0.push(run[k + 1].hist.last()),
        run[k + 1].hist.last() is Recv,
        ev_data(run[k + 1].hist[h0.len() as int]).len() >= 21,
        token_held(run[k + 1].slots[c].q.h3s.conn, ev_data(run[k + 1].hist[h0.len() as int]).subrange(ev_data(run[k + 1].hist[h0.len() as int]).len()
            - 16, ev_data(run[k + 1].hist[h0.len() as int]).len() as int)),
        reset_why(run[k].slots[c].q, run[k + 1].slots[c].q, ev_data(run[k + 1].hist[h0.len() as int])),
        0 <= born(led_of(run, units, k + 1).0.ls[j]) < h0.len(),
        life_like(h, run[k + 1], led_of(run, units, k + 1).0.ls[j], run[k + 1].slots[c].q),
        crate::came::turn_at(h0, r),
        run[k + 1].hist.is_prefix_of(h),
    ensures
        reset_held(h, cfg, ls, run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
{
    let w2 = led_of(run, units, k + 1).0;
    lemma_added_right(h, h0, run[k + 1], w2, c, j, i, r);
    lemma_reset_shut(h, cfg, run, units, ls, k, c, w2.ls[j].acts.take(i), h0.len() as int);
}

/// A token that was not one to take when the `Reset` came was held by a connection that had ended (`reset_shut_ok`).
#[verifier::spinoff_prover]
proof fn lemma_reset_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, a: Seq<Act>, n: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who.contains_key(c),
        led_of(run, units, k + 1).0.who[c] == led_of(run, units, k).0.who[c],
        life_grows(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], led_of(run, units, k + 1).0.ls[led_of(run, units, k).0.who[c]]),
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.len() <= a.len(),
        led_of(run, units, k + 1).0.ls[led_of(run, units, k).0.who[c]].acts == a.push(Act::Reset { at: n }),
        0 <= n < h.len() && h[n] is Recv,
        !reset_told(run[k + 1].slots[c].q.h3s.conn, ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int))
            ==> exists|to: Addr| #[trigger] is_held_to(h, a, ev_data(h[n]), to),
        reset_why(run[k].slots[c].q, run[k + 1].slots[c].q, ev_data(h[n])),
    ensures
        !reset_told(run[k + 1].slots[c].q.h3s.conn, ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int)) ==> reset_shut_ok(h, cfg, ls[led_of(run, units, k).0.who[c]], a, n),
{
    let d = ev_data(h[n]);
    if reset_told(run[k + 1].slots[c].q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) {
        return;
    }
    let j = led_of(run, units, k).0.who[c];
    let (x, y) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, k + 1).0.ls[j].acts);
    assert(x.is_prefix_of(a)) by {
        assert(y.take(x.len() as int) == x);
        assert(a.take(x.len() as int) =~= y.take(x.len() as int));
    }
    if run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing {
        crate::over_why::lemma_closing_drained(h, cfg, run, units, ls, k, c, a, n);
    } else {
        crate::over_why::lemma_drained_end(h, cfg, run, units, ls, k + 1, c, a, n);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// An act there was before unit `k`.
proof fn lemma_held_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int)
    requires
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(run[k + 1].hist),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        0 <= i < led_of(run, units, k).0.ls[j].acts.len(),
        reset_held(h, cfg, ls, whole(run, units, ls), run[k].hist.len() as int, led_of(run, units, k).0, j, i),
    ensures
        led_of(run, units, k + 1).0.ls[j].acts[i] == led_of(run, units, k).0.ls[j].acts[i],
        reset_held(h, cfg, ls, whole(run, units, ls), run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
{
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (a, b) = (r.0.ls[j].acts, r2.0.ls[j].acts);
    assert(life_grows(r.0.ls[j], r2.0.ls[j]));
    assert(b.take(a.len() as int)[i] == a[i]);
    assert(b.take(i) =~= a.take(i));
    if let Act::Reset { at } = a[i] {
        let m = whole(run, units, ls)[j];
        if reset_shut_beside(h, cfg, ls[j], m, a, i, at) {
            if exists|t: int| #[trigger] done_posn(h, cfg, m, a, i, t) {
                let t = choose|t: int| #[trigger] done_posn(h, cfg, m, a, i, t);
                assert(done_posn(h, cfg, m, b, i, t));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_act(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, i: int)
    requires
        told_run(h, cfg, run, units),
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        all_held(h, cfg, ls, whole(run, units, ls), run[k], led_of(run, units, k).0),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        0 <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
    ensures
        reset_held(h, cfg, ls, whole(run, units, ls), run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset ==> apart(run[k + 1], led_of(run, units, k + 1).0, j,
            led_of(run, units, k + 1).0.ls[j].acts[i]->Reset_at),
{
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        lemma_run_step(h, cfg, run, units, k);
        assert(reset_held(h, cfg, ls, whole(run, units, ls), run[k].hist.len() as int, w, j, i)) by {
            reveal(all_held);
        }
        lemma_held_on(h, cfg, ls, run, units, k, j, i);
        if let Act::Reset { at } = w.ls[j].acts[i] {
            assert(apart(run[k], w, j, at)) by {
                reveal(all_held);
            }
            assert(run[k].hist[at] is Recv && 0 <= at < run[k].hist.len()) by {
                assert(reset_held(h, cfg, ls, whole(run, units, ls), run[k].hist.len() as int, w, j, i));
                lemma_run_view(h, cfg, run, units, k);
                assert(h[at] == run[k].hist[at]);
            }
            assert(at != 0) by {
                lemma_run_view(h, cfg, run, units, 0);
                assert(h[0] == run[0].hist[0]);
            }
            crate::told_clean::lemma_apart_on(h, cfg, run, units, k, j, i, at);
        }
    } else if w2.ls[j].acts[i] is Reset {
        lemma_reset_told(h, cfg, run, units, ls, k, j, i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        told_run(h, cfg, run, units),
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k < units.len(),
        all_held(h, cfg, ls, whole(run, units, ls), run[k], led_of(run, units, k).0),
    ensures
        all_held(h, cfg, ls, whole(run, units, ls), run[k + 1], led_of(run, units, k + 1).0),
{
    let (w2, s2) = (led_of(run, units, k + 1).0, run[k + 1]);
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() implies #[trigger] reset_held(h, cfg, ls, whole(run, units, ls), s2.hist.len() as int, w2, j, i) by {
        lemma_held_act(h, cfg, run, units, ls, k, j, i);
    }
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() && (#[trigger] w2.ls[j].acts[i]) is Reset implies apart(s2, w2, j,
        w2.ls[j].acts[i]->Reset_at) by {
        lemma_held_act(h, cfg, run, units, ls, k, j, i);
    }
    assert(all_held(h, cfg, ls, whole(run, units, ls), s2, w2)) by {
        reveal(all_held);
    }
}

proof fn lemma_held_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        told_run(h, cfg, run, units),
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
    ensures
        all_held(h, cfg, ls, whole(run, units, ls), run[k], led_of(run, units, k).0),
    decreases k,
{
    if k > 0 {
        lemma_held_upto(h, cfg, run, units, ls, k - 1);
        lemma_held_unit(h, cfg, run, units, ls, k - 1);
    } else {
        reveal(all_held);
    }
}

/// Every reset of the run's lives was one to take (the reason of an end over a full table may need the whole life), and no datagram is two
/// connections'.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_resets(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
    ensures
        forall|j: int| 0 <= j < ls.len() ==> acts_reset_beside(h, cfg, #[trigger] ls[j], whole(run, units, ls)[j]),
        owned_once(ls),
{
    hide(server_ok_run);
    let k = units.len() as int;
    let w = led_of(run, units, k).0;
    assert(told_run(h, cfg, run, units)) by {
        reveal(told_run);
    }
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    lemma_held_upto(h, cfg, run, units, ls, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(world_ok(run[k], w)) by {
        reveal(led_at);
    }
    lemma_world_accounts(run[k], w);
    reveal(lives_are);
    reveal(all_held);
    assert forall|j: int| 0 <= j < ls.len() implies acts_reset_beside(h, cfg, #[trigger] ls[j], whole(run, units, ls)[j]) by {
        reveal(acts_reset_beside);
        assert forall|i: int| 0 <= i < ls[j].acts.len() implies ((#[trigger] ls[j].acts[i]) matches Act::Reset { at } ==> this_turns(
            h, ls[j].acts.take(i), at) && (reset_ok(h, ls[j].acts.take(i), at) || reset_shut_beside(h, cfg, ls[j], whole(run, units, ls)[j], ls[j].acts,
            i, at))) by {
            assert(reset_held(h, cfg, ls, whole(run, units, ls), run[k].hist.len() as int, w, j, i));
            assert(w.ls[j] == ls[j]);
        }
    }
    assert forall|j: int, x: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[x].acts[m], at)]
        0 <= j < ls.len() && 0 <= x < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[x].acts.len() && takes(ls[j].acts[i], at) && takes(
            ls[x].acts[m], at) implies j == x by {
        if ls[j].acts[i] is Reset {
            assert(apart(run[k], w, j, at));
            reveal(apart);
        } else if ls[x].acts[m] is Reset {
            assert(apart(run[k], w, x, at));
            reveal(apart);
        }
    }
}

} // verus!
