//! What a connection logged, and what its life did: the frames, packets and times of a life's acts are those of the logs of
//! `quic` (`SpecConn::out_log`, `rx_log`), so what `quic` proves of its logs holds of the bytes that crossed the wire. Each
//! lemma ends in clauses of `packet_allowed` and `frame_ok` (sent.rs).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::ack_track::ack_delay_field;
#[allow(unused_imports)]
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::credit::{credit_at, credit_ok, rx_till, within_credit};
#[cfg(verus_keep_ghost)]
use quic::api_spec::grants::{lemma_on_cat, on_stream, rfc_high, rfc_high_all, rfc_max_data, rfc_max_stream_data, rfc_max_streams};
#[cfg(verus_keep_ghost)]
use quic::api_spec::sent_log::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{log_pns, packets_frames, packets_pns};
#[allow(unused_imports)]
use quic::datagram::{SpecOutDatagram, SpecOutPacket, SpecPlain};
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rfc_acks::*;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{frames_of as rx_plain, log_frames, pkt_frames, rx_of};
#[cfg(verus_keep_ghost)]
use quic::streams::tx_init;
#[allow(unused_imports)]
use quic::tp::SpecTp;

verus! {

// ---- The folds of limits.rs are those of quic::api_spec::grants ----

/// The frames alone.
pub open spec fn plain(fs: Seq<Fr>) -> Seq<SpecFrame> {
    Seq::new(fs.len(), |i: int| fs[i].f)
}

proof fn lemma_plain_cat(a: Seq<Fr>, b: Seq<Fr>)
    ensures
        plain(a + b) == plain(a) + plain(b),
{
    assert(plain(a + b) =~= plain(a) + plain(b));
}

proof fn lemma_plain_frs(k: PacketKind, pn: u64, now: u64, peer: Addr, fs: Seq<SpecFrame>)
    ensures
        plain(frs(k, pn, now, peer, fs)) == fs,
{
    assert(plain(frs(k, pn, now, peer, fs)) =~= fs);
}

pub proof fn lemma_limits(fs: Seq<Fr>, id: u64, two_way: bool, m: u64)
    ensures
        max_data(fs, m) == rfc_max_data(plain(fs), m),
        max_stream_data(fs, id, m) == rfc_max_stream_data(plain(fs), id, m),
        max_streams(fs, two_way, m) == rfc_max_streams(plain(fs), two_way, m),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_limits(fs.drop_last(), id, two_way, m);
        assert(plain(fs).drop_last() =~= plain(fs.drop_last()));
    }
}

pub proof fn lemma_high(fs: Seq<Fr>, id: u64)
    ensures
        high(fs, id) == rfc_high(plain(fs), id),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_high(fs.drop_last(), id);
        assert(plain(fs).drop_last() =~= plain(fs.drop_last()));
    }
}

pub proof fn lemma_high_all(fs: Seq<Fr>)
    ensures
        high_all(fs) == rfc_high_all(plain(fs)),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let q = fs.drop_last();
        lemma_high_all(q);
        assert(plain(fs).drop_last() =~= plain(q));
        if let Some(id) = stream_of(fs.last().f) {
            lemma_high(fs, id);
            lemma_high(q, id);
        }
    }
}

/// More frames only raise the offsets.
proof fn lemma_high_more(a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    ensures
        rfc_high(a, id) <= rfc_high(a + b, id),
        rfc_high_all(a) <= rfc_high_all(a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_high_more(a, b.drop_last(), id);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// ---- The logs of a life ----

/// The packets opened, each with its time and the number of datagrams sent before it.
pub open spec fn took(h: Seq<Ev>, a: Seq<Act>) -> Seq<(SpecPlain, u64, nat)>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        let q = a.drop_last();
        match a.last() {
            Act::Opened { p, .. } => took(h, q).push((p, time_of(h, a), n_sent(q))),
            _ => took(h, q),
        }
    }
}

/// How many datagrams the acts `a` sent.
pub open spec fn n_sent(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        n_sent(a.drop_last()) + if a.last() is Sent { 1nat } else { 0 }
    }
}

/// The packets processed `l` are those that `a` opened.
pub open spec fn rx_is(h: Seq<Ev>, a: Seq<Act>, l: Seq<RxPkt>) -> bool {
    took(h, a) == Seq::new(l.len(), |i: int| (l[i].p, l[i].now, l[i].sent))
}

/// The datagrams `log` are those that `a` sent.
pub open spec fn tx_is(a: Seq<Act>, log: Seq<SpecOutDatagram>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        log.len() == 0
    } else {
        match a.last() {
            Act::Sent { ps, .. } => log.len() > 0 && log.last().packets == ps && tx_is(a.drop_last(), log.drop_last()),
            _ => tx_is(a.drop_last(), log),
        }
    }
}

/// Of the connection `v`, `a` is the life up to its datagram `m`, which holds the packets `ps`, built at `a`'s clock.
pub open spec fn sends_at(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: int, ps: Seq<SpecOutPacket>) -> bool {
    &&& 0 <= m < v.out_log.len() && v.out_log[m].packets == ps
    &&& tx_is(a, v.out_log.take(m))
    &&& rx_is(h, a, rx_till(v.rx_log, m))
    &&& all_at(ps, time_of(h, a))
}

/// The frames received, as `quic` counts them.
pub proof fn lemma_frames_in(h: Seq<Ev>, a: Seq<Act>, l: Seq<RxPkt>)
    requires
        rx_is(h, a, l),
    ensures
        plain(frames_in(h, a)) == rx_plain(rx_of(l)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(l.len() == took(h, a).len());
        assert(plain(frames_in(h, a)) =~= rx_plain(rx_of(l)));
    } else {
        let q = a.drop_last();
        let t = took(h, a);
        assert(l.len() == t.len());
        if let Act::Opened { at, p, .. } = a.last() {
            let l0 = l.drop_last();
            assert(t.drop_last() =~= took(h, q));
            assert(took(h, q) =~= Seq::new(l0.len(), |i: int| (l0[i].p, l0[i].now, l0[i].sent))) by {
                assert forall|i: int| 0 <= i < l0.len() implies took(h, q)[i] == (l0[i].p, l0[i].now, l0[i].sent) by {
                    assert(t[i] == took(h, q)[i]);
                }
            }
            lemma_frames_in(h, q, l0);
            assert(t.last() == (l.last().p, l.last().now, l.last().sent));
            let b = frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
            lemma_plain_cat(frames_in(h, q), b);
            lemma_plain_frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
            assert(rx_plain(rx_of(l)) =~= rx_plain(rx_of(l0)) + p.frames);
        } else {
            lemma_frames_in(h, q, l);
            assert(frames_in(h, a) =~= frames_in(h, q));
        }
    }
}

proof fn lemma_frames_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    ensures
        plain(frames_of(now, to, ps)) == packets_frames(ps),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert(plain(frames_of(now, to, ps)) =~= packets_frames(ps));
    } else {
        let x = ps.last();
        lemma_frames_of(now, to, ps.drop_last());
        lemma_plain_cat(frames_of(now, to, ps.drop_last()), frs(x.kind, x.pn, now, to, x.frames));
        lemma_plain_frs(x.kind, x.pn, now, to, x.frames);
    }
}

/// The frames sent, as `quic` counts them.
pub proof fn lemma_frames_out(h: Seq<Ev>, a: Seq<Act>, log: Seq<SpecOutDatagram>)
    requires
        tx_is(a, log),
    ensures
        plain(frames_out(h, a)) == log_frames(log),
        n_sent(a) == log.len(),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(plain(frames_out(h, a)) =~= log_frames(log));
    } else {
        let q = a.drop_last();
        if let Act::Sent { at, ps, .. } = a.last() {
            lemma_frames_out(h, q, log.drop_last());
            lemma_frames_of(ev_now(h[at]), ev_peer(h[at]), ps);
            lemma_plain_cat(frames_out(h, q), frames_of(ev_now(h[at]), ev_peer(h[at]), ps));
        } else {
            lemma_frames_out(h, q, log);
            assert(frames_out(h, a) =~= frames_out(h, q));
        }
    }
}

/// The frames sent before frame `i` of packet `j` of the datagram `ps`: what `packet_allowed` judges it by.
pub open spec fn before(h: Seq<Ev>, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int) -> Seq<Fr> {
    frames_out(h, a) + frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i))
}

proof fn lemma_packets_split(ps: Seq<SpecOutPacket>, j: int)
    requires
        0 <= j < ps.len(),
    ensures
        exists|r: Seq<SpecFrame>| packets_frames(ps) == #[trigger] (packets_frames(ps.take(j)) + ps[j].frames + r),
    decreases ps.len(),
{
    let q = ps.drop_last();
    if j == ps.len() - 1 {
        assert(ps.take(j) =~= q);
        assert(packets_frames(ps) =~= packets_frames(ps.take(j)) + ps[j].frames + Seq::<SpecFrame>::empty());
    } else {
        lemma_packets_split(q, j);
        assert(q.take(j) =~= ps.take(j));
        let x = packets_frames(ps.take(j)) + ps[j].frames;
        let r = choose|r: Seq<SpecFrame>| packets_frames(q) == #[trigger] (x + r);
        assert(packets_frames(ps) =~= x + (r + ps.last().frames));
    }
}

/// The item at `i` of `f` stands in `a + (b + f + r)` right after `a + b + f.take(i)`.
#[verifier::spinoff_prover]
proof fn lemma_at_cat(a: Seq<SpecFrame>, b: Seq<SpecFrame>, f: Seq<SpecFrame>, r: Seq<SpecFrame>, i: int)
    requires
        0 <= i < f.len(),
    ensures
        ({
            let (s, fs) = (a + b + f.take(i), a + (b + f + r));
            s.len() < fs.len() && fs.take(s.len() as int) == s && fs[s.len() as int] == f[i]
        }),
{
    let (s, fs) = (a + b + f.take(i), a + (b + f + r));
    assert(fs =~= s + (f.skip(i) + r));
    assert(f.skip(i)[0] == f[i]);
    assert(fs.take(s.len() as int) =~= s);
}

/// Where frame `i` of packet `j` of datagram `m` stands among the frames sent: after exactly those before it.
pub proof fn lemma_place(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: int, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int)
    requires
        sends_at(h, a, v, m, ps),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        ({
            let s = plain(before(h, a, now, to, ps, j, i));
            let fs = log_frames(v.out_log.take(m + 1));
            s.len() < fs.len() && fs.take(s.len() as int) == s && fs[s.len() as int] == ps[j].frames[i]
        }),
{
    let (log, f) = (v.out_log.take(m), ps[j].frames);
    lemma_frames_out(h, a, log);
    lemma_frames_of(now, to, ps.take(j));
    lemma_plain_frs(ps[j].kind, ps[j].pn, now, to, f.take(i));
    let (x, y, z) = (frames_out(h, a), frames_of(now, to, ps.take(j)), frs(ps[j].kind, ps[j].pn, now, to, f.take(i)));
    lemma_plain_cat(x, y);
    lemma_plain_cat(x + y, z);
    let s = plain(before(h, a, now, to, ps, j, i));
    assert(s == log_frames(log) + packets_frames(ps.take(j)) + f.take(i));
    let l1 = v.out_log.take(m + 1);
    assert(l1.drop_last() =~= log);
    let fs = log_frames(l1);
    assert(fs == log_frames(log) + packets_frames(ps));
    lemma_packets_split(ps, j);
    let r = choose|r: Seq<SpecFrame>| packets_frames(ps) == #[trigger] (packets_frames(ps.take(j)) + f + r);
    lemma_at_cat(log_frames(log), packets_frames(ps.take(j)), f, r, i);
}

// ---- B9: the client's limits (RFC 9000 §4) ----

/// `frame_ok`'s clauses on what a STREAM frame may carry, by the transport parameters `t`.
pub open spec fn stream_within(t: SpecTp, g: Seq<Fr>, s: Seq<Fr>, x: Fr) -> bool {
    x.f matches SpecFrame::Stream { stream_id: id, offset, data, .. } ==> {
        let e = offset + data.len();
        &&& e <= max_stream_data(g, id, if id % 4 == 0 { t.initial_max_stream_data_bidi_local } else { t.initial_max_stream_data_uni })
        &&& high_all(s.push(x)) <= max_data(g, t.initial_max_data)
        &&& id % 4 == 3 ==> id / 4 < max_streams(g, false, t.initial_max_streams_uni)
    }
}

/// Every STREAM frame sent is within the credit of the packets opened before it.
pub proof fn lemma_stream_within(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: int, t: SpecTp, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int)
    requires
        sends_at(h, a, v, m, ps),
        credit_ok(v),
        v.hs.peer_tp matches Some(p) && p@ == t,
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        stream_within(t, frames_in(h, a), before(h, a, now, to, ps, j, i), Fr { k: ps[j].kind, pn: ps[j].pn, now, peer: to, f: ps[j].frames[i] }),
{
    let x = Fr { k: ps[j].kind, pn: ps[j].pn, now, peer: to, f: ps[j].frames[i] };
    if let SpecFrame::Stream { stream_id: id, offset, data, .. } = x.f {
        let (g, s) = (frames_in(h, a), before(h, a, now, to, ps, j, i));
        reveal(credit_ok);
        assert(credit_at(v, m));
        lemma_frames_in(h, a, rx_till(v.rx_log, m));
        lemma_place(h, a, v, m, now, to, ps, j, i);
        let fs = log_frames(v.out_log.take(m + 1));
        assert(within_credit(t, plain(g), fs));
        let n = s.len() as int;
        let sx = s.push(x);
        assert(plain(sx) =~= fs.take(n + 1));
        assert(fs =~= fs.take(n + 1) + fs.skip(n + 1));
        lemma_high_more(fs.take(n + 1), fs.skip(n + 1), id);
        lemma_high_all(sx);
        assert(plain(sx).last() == x.f);
        assert(rfc_high(plain(sx), id) >= offset + data.len());
        let c = tx_init(id, t.initial_max_stream_data_bidi_local, t.initial_max_stream_data_uni);
        lemma_limits(g, id, false, c);
        lemma_limits(g, id, false, t.initial_max_data);
        lemma_limits(g, id, false, t.initial_max_streams_uni);
        assert(on_stream(plain(sx), id));
        lemma_on_cat(fs.take(n + 1), fs.skip(n + 1), id);
    }
}

// ---- RESET_STREAM's final size, no STREAM after it, and no *_BLOCKED (RFC 9000 §3.3, §19.4) ----

pub proof fn lemma_reset_exact(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: int, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int)
    requires
        sends_at(h, a, v, m, ps),
        resets_exact(v),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        ({
            let (f, s) = (ps[j].frames[i], before(h, a, now, to, ps, j, i));
            &&& f matches SpecFrame::ResetStream { stream_id, final_size, error_code } ==> {
                &&& final_size == high(s, stream_id)
                &&& forall|x: int| 0 <= x < s.len() ==> ((#[trigger] s[x]).f matches SpecFrame::ResetStream { stream_id: d, error_code: e, .. }
                    ==> d == stream_id ==> e == error_code)
            }
            &&& f matches SpecFrame::Stream { stream_id, .. } ==> !reset_by(s, stream_id)
            &&& !(f is DataBlocked) && !(f is StreamDataBlocked) && !(f is StreamsBlocked)
        }),
{
    reveal(resets_exact);
    let (f, s) = (ps[j].frames[i], before(h, a, now, to, ps, j, i));
    lemma_place(h, a, v, m, now, to, ps, j, i);
    let (fs, all) = (log_frames(v.out_log.take(m + 1)), log_frames(v.out_log));
    lemma_log_prefix(v.out_log, m + 1);
    let n = s.len() as int;
    assert(all[n] == f);
    assert(all.take(n) =~= plain(s)) by {
        assert forall|x: int| 0 <= x < n implies all[x] == plain(s)[x] by {
            assert(all[x] == fs[x] && fs.take(n)[x] == fs[x]);
        }
    }
    if let SpecFrame::ResetStream { stream_id, error_code, .. } = f {
        lemma_high(s, stream_id);
        assert forall|x: int| 0 <= x < s.len() implies ((#[trigger] s[x]).f matches SpecFrame::ResetStream { stream_id: d, error_code: e, .. }
            ==> d == stream_id ==> e == error_code) by {
            assert(all[x] == plain(s)[x]);
            assert(quic::api_spec::sent_log::same_code(all[x], all[n]));
        }
    }
    if let SpecFrame::Stream { stream_id, .. } = f {
        assert forall|x: int| 0 <= x < s.len() implies !((#[trigger] s[x]).f matches SpecFrame::ResetStream { stream_id: d, .. } && d == stream_id) by {
            assert(all[x] == plain(s)[x]);
            assert(!reset_of(all[x], stream_id));
        }
    }
}

/// The frames of the first datagrams come first.
proof fn lemma_log_prefix(log: Seq<SpecOutDatagram>, m: int)
    requires
        0 <= m <= log.len(),
    ensures
        log_frames(log.take(m)).len() <= log_frames(log).len(),
        forall|x: int| 0 <= x < log_frames(log.take(m)).len() ==> log_frames(log)[x] == #[trigger] log_frames(log.take(m))[x],
    decreases log.len(),
{
    if m == log.len() {
        assert(log.take(m) =~= log);
    } else {
        lemma_log_prefix(log.drop_last(), m);
        assert(log.drop_last().take(m) =~= log.take(m));
    }
}

// ---- ACK and RETIRE_CONNECTION_ID (RFC 9000 §13.1, §13.2.5, §19.16) ----

/// An opened packet of the log is an act of the life.
proof fn lemma_took(h: Seq<Ev>, a: Seq<Act>, i: int) -> (n: int)
    requires
        0 <= i < took(h, a).len(),
        opened_once(a),
    ensures
        0 <= n < a.len(),
        a[n] matches Act::Opened { p, .. } && p == took(h, a)[i].0,
        opened_time(h, a, took(h, a)[i].0.kind, took(h, a)[i].0.pn) == took(h, a)[i].1,
    decreases a.len(),
{
    let q = a.drop_last();
    let x = took(h, a)[i].0;
    assert(opened_once(q)) by {
        assert forall|b: int| 0 <= b < q.len() implies (#[trigger] q[b] matches Act::Opened { p, .. } ==> !was_opened(q.take(b), p.kind, p.pn)) by {
            assert(q[b] == a[b] && q.take(b) =~= a.take(b));
        }
    }
    if i < took(h, q).len() {
        let n = lemma_took(h, q, i);
        assert(took(h, a)[i] == took(h, q)[i]);
        assert(a[n] == q[n]);
        if let Act::Opened { p, .. } = a.last() {
            assert(a[a.len() - 1] is Opened);
            assert(a.take(a.len() - 1) =~= q);
            assert(was_opened(q, x.kind, x.pn));
        }
        n
    } else {
        a.len() - 1
    }
}

/// No packet is opened twice (`taken_ok`).
pub open spec fn opened_once(a: Seq<Act>) -> bool {
    forall|b: int| 0 <= b < a.len() ==> (#[trigger] a[b] matches Act::Opened { p, .. } ==> !was_opened(a.take(b), p.kind, p.pn))
}

/// `frame_ok`'s clauses on an ACK, but for ECN: only packets opened, with the time since the largest was, 0 below 1-RTT.
pub open spec fn ack_true(h: Seq<Ev>, a: Seq<Act>, exp: u64, k: PacketKind, x: SpecAck) -> bool {
    &&& forall|n: u64| #[trigger] ack_contains(x, n) ==> was_opened(a, k, n)
    &&& x.delay == if k is OneRtt { ack_delay_field(time_of(h, a), opened_time(h, a, k, x.largest), exp) } else { 0 }
}

/// The client gave us connection ID `q`, or told us to retire it.
pub open spec fn may_retire(g: Seq<Fr>, q: u64) -> bool {
    q == 0 || exists|i: int| 0 <= i < g.len() && retires((#[trigger] g[i]).f, q)
}

pub proof fn lemma_ack_true(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: int, exp: u64, ps: Seq<SpecOutPacket>, j: int, i: int)
    requires
        sends_at(h, a, v, m, ps),
        acks_after(v.out_log, v.rx_log, exp),
        opened_once(a),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        ps[j].frames[i] matches SpecFrame::Ack(x) ==> ack_true(h, a, exp, ps[j].kind, x),
        ps[j].frames[i] matches SpecFrame::RetireConnectionId(q) ==> may_retire(frames_in(h, a), q),
{
    reveal(acks_after);
    reveal(all_at);
    let (l, u) = (v.rx_log, rx_till(v.rx_log, m));
    let (k, f, at) = (ps[j].kind, ps[j].frames[i], time_of(h, a));
    assert(v.out_log[m].packets[j].frames[i] == f);
    assert(ps[j].at == at);
    assert(ack_after(l, k, f, m, at, exp));
    if let SpecFrame::Ack(x) = f {
        assert forall|n: u64| #[trigger] ack_contains(x, n) implies was_opened(a, k, n) by {
            assert(rx_by(l, k, n, m));
            let y = choose|y: int| 0 <= y < l.len() && (#[trigger] l[y]).p.kind == k && l[y].p.pn == n && l[y].sent <= m;
            let z = lemma_till_has(l, m, y);
            let w = lemma_took(h, a, z);
            assert(took(h, a)[z] == (u[z].p, u[z].now, u[z].sent));
        }
        if k is OneRtt {
            assert(delay_from(l, x.largest, m, at, exp, x.delay));
            let y = choose|y: int| 0 <= y < l.len() && (#[trigger] l[y]).p.kind is OneRtt && l[y].p.pn == x.largest && l[y].sent <= m
                && x.delay == ack_delay_field(at, l[y].now, exp);
            let z = lemma_till_has(l, m, y);
            let w = lemma_took(h, a, z);
            assert(took(h, a)[z] == (u[z].p, u[z].now, u[z].sent));
        }
    }
    if let SpecFrame::RetireConnectionId(q) = f {
        if q != 0 {
            let (y, e) = choose|y: int, e: int| 0 <= y < l.len() && 0 <= e < l[y].p.frames.len() && retires(#[trigger] l[y].p.frames[e], q)
                && l[y].sent <= m;
            let z = lemma_till_has(l, m, y);
            let n = lemma_frame_at(u, z, e);
            lemma_frames_in(h, a, u);
            let g = frames_in(h, a);
            assert(plain(g).len() == g.len() && rx_plain(rx_of(u)).len() == rx_of(u).len());
            assert(plain(g)[n] == g[n].f);
            assert(retires(g[n].f, q));
        }
    }
}

proof fn lemma_till_has(l: Seq<RxPkt>, m: int, y: int) -> (z: int)
    requires
        0 <= y < l.len(),
        l[y].sent <= m,
    ensures
        0 <= z < rx_till(l, m).len(),
        rx_till(l, m)[z] == l[y],
    decreases l.len(),
{
    if y == l.len() - 1 {
        rx_till(l, m).len() - 1
    } else {
        lemma_till_has(l.drop_last(), m, y)
    }
}

proof fn lemma_frame_at(l: Seq<RxPkt>, y: int, e: int) -> (n: int)
    requires
        0 <= y < l.len(),
        0 <= e < l[y].p.frames.len(),
    ensures
        0 <= n < rx_of(l).len(),
        rx_plain(rx_of(l))[n] == l[y].p.frames[e],
    decreases l.len(),
{
    let q = rx_of(l.drop_last());
    if y == l.len() - 1 {
        assert(pkt_frames(l.last())[e].f == l[y].p.frames[e]);
        q.len() + e
    } else {
        lemma_frame_at(l.drop_last(), y, e)
    }
}

// ---- B3: no packet number twice (RFC 9000 §12.3) ----

/// A packet sent earlier is in the log of its space.
proof fn lemma_pkt_pn(h: Seq<Ev>, a: Seq<Act>, log: Seq<SpecOutDatagram>, i: int) -> (n: int)
    requires
        tx_is(a, log),
        0 <= i < pkts(h, a).len(),
    ensures
        0 <= n < log_pns(log, pkts(h, a)[i].k).len(),
        log_pns(log, pkts(h, a)[i].k)[n] == pkts(h, a)[i].pn,
    decreases a.len(),
{
    let q = a.drop_last();
    let k = pkts(h, a)[i].k;
    match a.last() {
        Act::Sent { ps, .. } => {
            let u = pkts(h, q);
            if i < u.len() {
                lemma_pkt_pn(h, q, log.drop_last(), i)
            } else {
                let n = lemma_pn_in(ps, i - u.len());
                log_pns(log.drop_last(), k).len() + n
            }
        },
        _ => {
            assert(pkts(h, a) =~= pkts(h, q));
            lemma_pkt_pn(h, q, log, i)
        },
    }
}

proof fn lemma_pn_in(ps: Seq<SpecOutPacket>, j: int) -> (n: int)
    requires
        0 <= j < ps.len(),
    ensures
        0 <= n < packets_pns(ps, ps[j].kind).len(),
        packets_pns(ps, ps[j].kind)[n] == ps[j].pn,
    decreases ps.len(),
{
    if j == ps.len() - 1 {
        packets_pns(ps, ps[j].kind).len() - 1
    } else {
        lemma_pn_in(ps.drop_last(), j)
    }
}

/// `packet_allowed`'s clause: every packet number is above those sent before in its space.
pub proof fn lemma_pn_fresh(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, m: int, ps: Seq<SpecOutPacket>, j: int)
    requires
        sends_at(h, a, v, m, ps),
        pns_once(v),
        0 <= j < ps.len(),
    ensures
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == ps[j].kind ==> pkts(h, a)[i].pn < ps[j].pn,
{
    reveal(pns_once);
    let k = ps[j].kind;
    let (l0, l1) = (v.out_log.take(m), v.out_log.take(m + 1));
    assert(l1.drop_last() =~= l0);
    let n = lemma_pn_in(ps, j);
    let y = log_pns(l0, k).len() + n;
    assert(log_pns(l1, k)[y] == ps[j].pn);
    lemma_pns_prefix(v.out_log, k, m + 1);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k implies pkts(h, a)[i].pn < ps[j].pn by {
        let x = lemma_pkt_pn(h, a, l0, i);
        assert(log_pns(l1, k)[x] == log_pns(l0, k)[x]);
        assert(log_pns(v.out_log, k)[x] < log_pns(v.out_log, k)[y]);
    }
}

proof fn lemma_pns_prefix(log: Seq<SpecOutDatagram>, k: PacketKind, m: int)
    requires
        0 <= m <= log.len(),
    ensures
        log_pns(log.take(m), k).len() <= log_pns(log, k).len(),
        forall|x: int| 0 <= x < log_pns(log.take(m), k).len() ==> log_pns(log, k)[x] == #[trigger] log_pns(log.take(m), k)[x],
    decreases log.len(),
{
    if m == log.len() {
        assert(log.take(m) =~= log);
    } else {
        lemma_pns_prefix(log.drop_last(), k, m);
        assert(log.drop_last().take(m) =~= log.take(m));
    }
}

} // verus!
