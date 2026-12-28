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
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::cid_went::gone_under;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::rfc_cids::{gives, told_prior};
use quic::rfc_conn::{frames_of as rx_specs, log_frames, rx_of};
use quic::rfc_resets::{reset_by as token_by, reset_told};
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_credit::plain_frames;
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::glue::TlsCall;
use quic::datagram::SpecPlain;
use quic::rfc_tokens::{token_held, held_told};
use quictls::resets::{fell, lemma_receive_drained, lemma_reset_drained, quiet, tail_of};
use quictls::why_known::{lemma_fell_known, reason_by};

verus! {

// =====================================================================================================================
// What is said of a life
// =====================================================================================================================

/// What `act_ok` asks of a `Reset`, of every one of life `l`.
#[verifier::opaque]
pub open spec fn acts_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Reset { at } ==> this_turns(h, l.acts.take(i), at) && reset_let(
        h, cfg, l, l.acts.take(i), at))
}

/// The unit that took the connection from `p` to `q` found the token `t` to be one to take: of an ID in use, or, once the connection had closed,
/// in use when it did. Then `p` was closing already, or `q` has the reason that it closed for.
pub open spec fn token_for(p: SpecQuicServer, q: SpecQuicServer, t: Seq<u8>) -> bool {
    ||| reset_told(q.h3s.conn, t)
    ||| held_told(q.h3s.conn, t) && shut_for(p, q)
}

/// The connection had closed: before the unit, or by it and for a reason that its record has.
pub open spec fn shut_for(p: SpecQuicServer, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Draining && (p.h3s.conn.v_phase_spec() is Closing || (q.h3s.conn.v_close_spec() matches Some((app, c, _)) && !app && reason_by(
        false, q, c)))
}

/// `h[at]` came with a token that the acts `a` say was one to take, or had been when the connection closed.
pub open spec fn token_to(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    0 <= at < h.len() && h[at] is Recv && (reset_ok(h, a, at) || held_to(h, a, ev_data(h[at])))
}

/// If act `i` of life `j` is a `Reset`, its datagram is one of the first `n` events, is given to no other life, and reset this one. (That a
/// connection reset so had closed, and why, is `reset_shut`'s, of the lives in the end.)
pub open spec fn reset_held(h: Seq<Ev>, n: int, w: World, j: int, i: int) -> bool {
    w.ls[j].acts[i] matches Act::Reset { at } ==> {
        &&& 0 <= at < n
        &&& w.owner.contains_key(at) ==> w.owner[at] == j
        &&& this_turns(h, w.ls[j].acts.take(i), at)
        &&& token_to(h, w.ls[j].acts.take(i), at)
    }
}

/// So it is of all of `w`, and no datagram resets two.
#[verifier::opaque]
spec fn all_held(h: Seq<Ev>, n: int, w: World) -> bool {
    &&& forall|j: int, i: int| 0 <= j < w.ls.len() && 0 <= i < w.ls[j].acts.len() ==> #[trigger] reset_held(h, n, w, j, i)
    &&& forall|j: int, i: int, k: int, m: int| #![trigger w.ls[j].acts[i], w.ls[k].acts[m]]
        0 <= j < w.ls.len() && 0 <= i < w.ls[j].acts.len() && 0 <= k < w.ls.len() && 0 <= m < w.ls[k].acts.len() && w.ls[j].acts[i] is Reset
            && w.ls[k].acts[m] == w.ls[j].acts[i] ==> j == k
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
    quic::rfc_tokens::lemma_held_told(q.h3s.conn, d.skip(d.len() - 16));
    lemma_told_acts(h, a, q, d);
}

/// The same of a token that its logs say it held when it ended.
#[verifier::spinoff_prover]
proof fn lemma_told_acts(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, d: Seq<u8>)
    requires
        bare(frames_in(h, a)) == plain_frames(rx_pkts(q.h3s.conn)),
        got_pkts(raw(h, a)) == rx_pkts(q.h3s.conn),
        sents(a) == sent_log(q),
        d.len() >= 21,
        held_told(q.h3s.conn, d.skip(d.len() - 16)),
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        exists|to: Addr| #[trigger] is_held_to(h, a, d, to),
{
    let (v, t, fs) = (q.h3s.conn, d.skip(d.len() - 16), frames_in(h, a));
    let (ps, out) = (rx_pkts(v), v.out_log);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let (i, j, s, c) = choose|i: int, j: int, s: u64, c: Seq<u8>| #[trigger] token_held(v, i, j, s, c, t);
    assert(token_held(v, i, j, s, c, t)) by {
        reveal(held_told);
    }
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
            let l = quic::rfc_tokens::whole_log(v);
            assert(l == v.rx_log.drop_last());
            assert(l[i2].p == ps[i2]);
            assert(quic::conn::frame_retires_below(l[i2].p.frames[j2], s));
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
proof fn lemma_reset_right(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, p: SpecQuicServer, q: SpecQuicServer)
    requires
        l.acts == a.push(Act::Reset { at: n }),
        told_by(h, cfg.chains, l, q.log),
        pkts_told(q),
        sents(l.acts) == sent_log(q),
        0 <= n < h.len() && h[n] is Recv,
        ev_data(h[n]).len() >= 21,
        token_for(p, q, ev_data(h[n]).subrange(ev_data(h[n]).len() - 16, ev_data(h[n]).len() as int)),
    ensures
        token_to(h, a, n),
        reset_ok(h, a, n) || shut_for(p, q),
{
    let b = l.acts;
    assert(b.drop_last() =~= a);
    assert(frames_in(h, b) =~= frames_in(h, a));
    lemma_in_log(h, cfg.chains, l, q.log);
    reveal(pkts_told);
    quictls::api_spec::qs_credit::lemma_rx_plain(q.h3s.conn.rx_log);
    let d = ev_data(h[n]);
    if reset_told(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) {
        lemma_token_acts(h, a, q, d);
    } else {
        assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
        reveal(told_by);
        lemma_pkts_norm(raw(h, b));
        lemma_pkts_norm(q.log);
        assert(raw(h, b).drop_last() =~= raw(h, a));
        lemma_told_acts(h, a, q, d);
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

/// The unit that took a datagram up and left the connection of slot `c`, open or closing, reset: the datagram went to that connection, and the token
/// at its end is one to take.
#[verifier::spinoff_prover]
proof fn lemma_unit_reset(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !(u is Transmit || u is Observe),
        taken_up(old, new) is Some,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        reset_now(Some(old.slots[c].q), new.slots[c].q),
    ensures
        ({
            let n = old.hist.len() as int;
            let d = ev_data(new.hist[n]);
            &&& u is Datagram && u->Datagram_d == d
            &&& new.hist == old.hist.push(new.hist.last()) && new.hist.last() is Recv
            &&& route_spec(old.route, d) == SpecRoute::Existing(c) || route_spec(old.route, d) == SpecRoute::Reset(c)
            &&& d.len() >= 21 && token_for(old.slots[c].q, new.slots[c].q, d.subrange(d.len() - 16, d.len() as int))
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(p != q);
    assert(u is Datagram);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    let e = Ev::Recv { now, from, bytes: d };
    match route_spec(old.route, d) {
        SpecRoute::Existing(b) => {
            assert(b == c);
            assert(new.hist.last() == e);
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_receive_drained(p, d, path, now, rnd, q, ev);
            if p.h3s.conn.v_phase_spec() is Open && fell(p.h3s.conn, q.h3s.conn) {
                lemma_fell_known(p, d, path, now, rnd, q, ev);
            }
        },
        SpecRoute::Reset(b) => {
            assert(b == c);
            assert(new.hist.last() == e);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
            lemma_reset_drained(p, tail, now, q, ev);
        },
        _ => {
            assert(false);
        },
    }
}

/// A `Reset` among what a unit's end says of a connection is all of it.
proof fn lemma_said_reset(p: Option<SpecQuicServer>, q: SpecQuicServer, a: Seq<Act>, at: Option<int>, i: int)
    requires
        0 <= i < said_acts(p, q, a, at).len(),
        said_acts(p, q, a, at)[i] is Reset,
    ensures
        i == 0,
        at is Some && reset_now(p, q),
        said_acts(p, q, a, at) == seq![Act::Reset { at: at->0 }],
{
    lemma_reads_kind(read_now(q), a, all_ids());
    lemma_reads_kind(read_last(p, q), a, all_ids());
    lemma_replies_kind(q, a, all_ids());
}

/// What life `j` said at the unit's end, after the acts it had.
pub proof fn lemma_said_of(old: SpecServer, new: SpecServer, m: World, j: int)
    requires
        0 <= j < m.ls.len(),
    ensures
        said_next(old, new, m).ls.len() == m.ls.len(),
        !led(m, j) ==> said_next(old, new, m).ls[j] == m.ls[j],
        led(m, j) ==> m.who.contains_key(leader(m, j)) && m.who[leader(m, j)] == j && said_next(old, new, m).ls[j].acts == m.ls[j].acts + said_acts(
            conn_in(old, leader(m, j)), new.slots[leader(m, j)].q, m.ls[j].acts, taken_up(old, new)),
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
proof fn lemma_ended_reset(old: SpecServer, new: SpecServer, m: World, j: int, i: int) -> (c: ConnId)
    requires
        0 <= j < m.ls.len(),
        m.ls[j].acts.len() <= i < said_next(old, new, m).ls[j].acts.len(),
        said_next(old, new, m).ls[j].acts[i] is Reset,
    ensures
        m.who.contains_key(c) && m.who[c] == j,
        taken_up(old, new) is Some,
        reset_now(conn_in(old, c), new.slots[c].q),
        said_next(old, new, m).ls[j].acts == said_next(old, new, m).ls[j].acts.take(i).push(Act::Reset { at: old.hist.len() as int }),
{
    lemma_said_of(old, new, m, j);
    assert(led(m, j));
    let (c, b, z) = (leader(m, j), m.ls[j].acts, said_next(old, new, m).ls[j].acts);
    let (p, q, at) = (conn_in(old, c), new.slots[c].q, taken_up(old, new));
    lemma_said_reset(p, q, b, at, i - b.len());
    lemma_one_more(z, b, said_acts(p, q, b, at), Act::Reset { at: at->0 }, i);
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
        taken_up(old, new) is Some,
        reset_now(conn_in(old, c), new.slots[c].q),
        acts_next(old, u, new, w).ls[j].acts == acts_next(old, u, new, w).ls[j].acts.take(i).push(Act::Reset { at: old.hist.len() as int }),
{
    let m = moved_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    assert(said_on(m.ls[j], acts_next(old, u, new, w).ls[j]));
    if i < m.ls[j].acts.len() {
        lemma_moved_none(old, u, new, w, j, i);
    }
    assert(!(u is Transmit || u is Observe));
    assert(acts_next(old, u, new, w) == said_next(old, new, m)) by {
        reveal(acts_next);
    }
    lemma_ended_reset(old, new, m, j, i)
}

/// And it is by the unit's datagram, which went to that slot.
#[verifier::spinoff_prover]
proof fn lemma_new_reset(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int) -> (c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < acts_next(old, u, new, w).ls[j].acts.len(),
        acts_next(old, u, new, w).ls[j].acts[i] is Reset,
        forall|x: ConnId| #[trigger] moved_next(old, u, new, w).who.contains_key(x) ==> new.slots.contains_key(x),
    ensures
        ({
            let (w2, n) = (acts_next(old, u, new, w), old.hist.len() as int);
            let d = ev_data(new.hist[n]);
            &&& reset_to(old, u, w, c, j)
            &&& w2.who.contains_key(c) && w2.who[c] == j
            &&& w2.ls[j].acts == w2.ls[j].acts.take(i).push(Act::Reset { at: n })
            &&& w2.owner.contains_key(n) ==> w2.owner[n] == j
            &&& new.hist == old.hist.push(new.hist.last()) && new.hist.last() is Recv
            &&& d.len() >= 21 && token_for(old.slots[c].q, new.slots[c].q, d.subrange(d.len() - 16, d.len() as int))
        }),
{
    let c = lemma_added_reset(old, u, new, w, j, i);
    assert(old.slots.contains_key(c));
    lemma_unit_reset(old, u, new, c);
    lemma_moved(old, u, new, w);
    assert(w.who.dom().contains(c));
    assert(!w.owner.contains_key(old.hist.len() as int));
    reveal(moved_next);
    c
}

/// The unit's datagram went to slot `c`, which leads life `j`.
pub open spec fn reset_to(old: SpecServer, u: Unit, w: World, c: ConnId, j: int) -> bool {
    &&& w.who.contains_key(c) && w.who[c] == j
    &&& u is Datagram
    &&& route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(c) || route_spec(old.route, u->Datagram_d) == SpecRoute::Reset(c)
}

proof fn lemma_prefixed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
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
    assert(s.hist[born(l)] is Recv) by {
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
proof fn lemma_unit_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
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
    let n = old.hist.len() as int;
    let d = ev_data(new.hist[n]);
    &&& reset_to(old, u, w, c, j)
    &&& w2.who.contains_key(c) && w2.who[c] == j
    &&& w2.ls[j].acts == w2.ls[j].acts.take(i).push(Act::Reset { at: n })
    &&& w2.owner.contains_key(n) ==> w2.owner[n] == j
    &&& new.hist == old.hist.push(new.hist.last()) && new.hist.last() is Recv
    &&& d.len() >= 21 && token_for(old.slots[c].q, new.slots[c].q, d.subrange(d.len() - 16, d.len() as int))
    // a life begun before
    &&& 0 <= born(w2.ls[j]) < n
}

/// The same over the ledger's step.
#[verifier::spinoff_prover]
proof fn lemma_led_reset(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int, i: int) -> (c: ConnId)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        world_ok(new, led_next(old, u, new, p, r).0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        0 <= j < led_next(old, u, new, p, r).0.ls.len(),
        (if j < r.0.ls.len() { r.0.ls[j].acts.len() } else { 0 }) <= i < led_next(old, u, new, p, r).0.ls[j].acts.len(),
        led_next(old, u, new, p, r).0.ls[j].acts[i] is Reset,
    ensures
        reset_added(old, u, new, r.0, led_next(old, u, new, p, r).0, c, j, i),
        reset_to(old, u, r.0, c, j),
        u is Datagram,
        old.hist.len() > 0,
        led_next(old, u, new, p, r).0.who.contains_key(c) && led_next(old, u, new, p, r).0.who[c] == j,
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
    assert(ticks_ok(old.hist, w.ls[j]) && life_grows(w.ls[j], l)) by {
        assert(w.who.contains_key(c));
    }
    assert(l.acts.take(w.ls[j].acts.len() as int)[0] == l.acts[0]);
    assert(born(l) == born(w.ls[j]));
    c
}

/// What the new view says of the life that a `Reset` ended.
proof fn lemma_added_right(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, i: int, r: int)
    requires
        reset_added(old, u, new, w, w2, c, j, i),
        life_like(h, new, w2.ls[j], new.slots[c].q),
        crate::came::turn_at(old.hist, r),
        new.hist.is_prefix_of(h),
        0 <= i < w2.ls[j].acts.len(),
    ensures
        reset_held(h, new.hist.len() as int, w2, j, i),
        w2.ls[j].acts[i] == (Act::Reset { at: old.hist.len() as int }),
        reset_ok(h, w2.ls[j].acts.take(i), old.hist.len() as int) || shut_for(old.slots[c].q, new.slots[c].q),
{
    reveal(life_like);
    let (l, n) = (w2.ls[j], old.hist.len() as int);
    let a = l.acts.take(i);
    assert(a.len() == i);
    assert(l.acts[i] == a.push(Act::Reset { at: n })[i]);
    assert(h[n] == new.hist[n]);
    assert(new.hist[born(l)] == old.hist[born(l)]);
    lemma_reset_right(h, new.cfg, l, a, n, old.slots[c].q, new.slots[c].q);
    lemma_reset_turn(h, old.hist, new.hist, l, a, r);
}

/// The `Reset` that unit `k` added, and the slot `c` it went to.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        (if j < led_of(run, units, k).0.ls.len() { led_of(run, units, k).0.ls[j].acts.len() } else { 0 }) <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
        led_of(run, units, k + 1).0.ls[j].acts[i] is Reset,
    ensures
        reset_held(h, run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
        led_of(run, units, k + 1).0.ls[j].acts[i] == (Act::Reset { at: run[k].hist.len() as int }),
        reset_to(run[k], units[k], led_of(run, units, k).0, c, j),
        led_of(run, units, k + 1).0.who.contains_key(c) && led_of(run, units, k + 1).0.who[c] == j,
        led_of(run, units, k + 1).0.ls[j].acts == led_of(run, units, k + 1).0.ls[j].acts.take(i).push(Act::Reset { at: run[k].hist.len() as int }),
        reset_ok(h, led_of(run, units, k + 1).0.ls[j].acts.take(i), run[k].hist.len() as int) || shut_for(run[k].slots[c].q, run[k + 1].slots[c].q),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, at) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    lemma_led_step(h, cfg, run, units, k);
    lemma_prefixed(h, cfg, run, units, k + 1);
    assert(r2 == led_next(old, u, new, at, r));
    let c = lemma_led_reset(old, u, new, at, r, j, i);
    lemma_view_told(h, cfg, run, units, k + 1, c);
    lemma_unit_turn(h, cfg, run, units, k);
    lemma_added_right(h, old, u, new, r.0, r2.0, c, j, i, at.0);
    c
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// An act there was before unit `k`.
proof fn lemma_held_on(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int)
    requires
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(run[k + 1].hist),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        0 <= i < led_of(run, units, k).0.ls[j].acts.len(),
        reset_held(h, run[k].hist.len() as int, led_of(run, units, k).0, j, i),
    ensures
        led_of(run, units, k + 1).0.ls[j].acts[i] == led_of(run, units, k).0.ls[j].acts[i],
        reset_held(h, run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
{
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (a, b) = (r.0.ls[j].acts, r2.0.ls[j].acts);
    assert(life_grows(r.0.ls[j], r2.0.ls[j]));
    assert(b.take(a.len() as int)[i] == a[i]);
    assert(b.take(i) =~= a.take(i));
    if let Act::Reset { at } = a[i] {
        assert(r2 == led_next(run[k], units[k], run[k + 1], place_of(run, units, k), r));
        if r2.0.owner.contains_key(at) {
            crate::attributed::lemma_owner_back(run[k], units[k], run[k + 1], place_of(run, units, k), r, at);
        }
    }
}

/// Act `i` of life `j` in `w2`, one unit after `w`: it was there, or it is no reset or one by the unit's datagram, `h[n]`.
spec fn act_from(old: SpecServer, u: Unit, w: World, w2: World, j: int, i: int) -> bool {
    let (n, x) = (old.hist.len() as int, w2.ls[j].acts[i]);
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        x == w.ls[j].acts[i] && (x is Reset ==> x->Reset_at < n)
    } else {
        x is Reset ==> x->Reset_at == n && exists|c: ConnId| #[trigger] reset_to(old, u, w, c, j)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_act(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        all_held(h, run[k].hist.len() as int, led_of(run, units, k).0),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        0 <= i < led_of(run, units, k + 1).0.ls[j].acts.len(),
    ensures
        reset_held(h, run[k + 1].hist.len() as int, led_of(run, units, k + 1).0, j, i),
        act_from(run[k], units[k], led_of(run, units, k).0, led_of(run, units, k + 1).0, j, i),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        lemma_led_step(h, cfg, run, units, k);
        assert(reset_held(h, run[k].hist.len() as int, w, j, i)) by {
            reveal(all_held);
        }
        lemma_held_on(h, run, units, k, j, i);
    } else if w2.ls[j].acts[i] is Reset {
        let c = lemma_reset_told(h, cfg, run, units, k, j, i);
        assert(reset_to(run[k], units[k], w, c, j));
    }
}

/// No datagram resets two, one unit on.
proof fn lemma_held_pairs(h: Seq<Ev>, old: SpecServer, u: Unit, w: World, n2: int, w2: World)
    requires
        all_held(h, old.hist.len() as int, w),
        forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() ==> #[trigger] reset_held(h, n2, w2, j, i),
        forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() ==> #[trigger] act_from(old, u, w, w2, j, i),
    ensures
        all_held(h, n2, w2),
{
    reveal(all_held);
    assert forall|j: int, i: int, x: int, m: int| #![trigger w2.ls[j].acts[i], w2.ls[x].acts[m]]
        0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() && 0 <= x < w2.ls.len() && 0 <= m < w2.ls[x].acts.len() && w2.ls[j].acts[i] is Reset
            && w2.ls[x].acts[m] == w2.ls[j].acts[i] implies j == x by {
        assert(act_from(old, u, w, w2, j, i) && act_from(old, u, w, w2, x, m));
        if j < w.ls.len() && i < w.ls[j].acts.len() {
            assert(w.ls[j].acts[i] == w.ls[x].acts[m]);
        } else {
            let c = choose|c: ConnId| #[trigger] reset_to(old, u, w, c, j);
            let e = choose|c: ConnId| #[trigger] reset_to(old, u, w, c, x);
            assert(c == e);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_held_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        all_held(h, run[k].hist.len() as int, led_of(run, units, k).0),
    ensures
        all_held(h, run[k + 1].hist.len() as int, led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    let (w, w2, n2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0, run[k + 1].hist.len() as int);
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() implies #[trigger] reset_held(h, n2, w2, j, i) by {
        lemma_held_act(h, cfg, run, units, k, j, i);
    }
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() implies #[trigger] act_from(run[k], units[k], w, w2, j, i) by {
        lemma_held_act(h, cfg, run, units, k, j, i);
    }
    lemma_held_pairs(h, run[k], units[k], w, n2, w2);
}

proof fn lemma_held_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_held(h, run[k].hist.len() as int, led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_held_upto(h, cfg, run, units, k - 1);
        lemma_held_unit(h, cfg, run, units, k - 1);
    } else {
        reveal(all_held);
    }
}

/// Every reset of the run's lives had a token to take (`reset_closed` has the rest of it), and no datagram is two connections'.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_resets(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
    ensures
        forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> ((#[trigger] ls[j].acts[i]) matches Act::Reset { at } ==> this_turns(
            h, ls[j].acts.take(i), at) && token_to(h, ls[j].acts.take(i), at)),
        owned_once(ls),
{
    hide(server_ok_run);
    let k = units.len() as int;
    let w = led_of(run, units, k).0;
    lemma_held_upto(h, cfg, run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(world_ok(run[k], w)) by {
        reveal(led_at);
    }
    lemma_world_accounts(run[k], w);
    reveal(lives_are);
    reveal(all_held);
    assert forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() implies ((#[trigger] ls[j].acts[i]) matches Act::Reset { at } ==> this_turns(
        h, ls[j].acts.take(i), at) && token_to(h, ls[j].acts.take(i), at)) by {
        assert(reset_held(h, run[k].hist.len() as int, w, j, i));
    }
    assert forall|j: int, x: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[x].acts[m], at)]
        0 <= j < ls.len() && 0 <= x < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[x].acts.len() && takes(ls[j].acts[i], at) && takes(
            ls[x].acts[m], at) implies j == x by {
        assert(owns(run[k].hist, w.owner, w.ls[j], j) && owns(run[k].hist, w.owner, w.ls[x], x));
        assert(reset_held(h, run[k].hist.len() as int, w, j, i) && reset_held(h, run[k].hist.len() as int, w, x, m));
    }
}

} // verus!
