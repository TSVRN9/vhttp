//! The server may sleep once the response is out: nothing it owes is kept, and no timer is due within `nap` (RFC 9002 §6.2.1's
//! kGranularity is the least a probe timeout is made of).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::owing;
#[cfg(verus_keep_ghost)]
use crate::critic::alert::lemma_one_chunk;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use h3::conn::{goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;
#[cfg(verus_keep_ghost)]
use quic::frame::{spec_frame_type, SpecFrame};
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};

verus! {

/// `asleep_ok`, opaque.
#[verifier::opaque]
pub open spec fn sleeps_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    asleep_ok(h, cfg, l, a, until)
}

// ---------------------------------------------------------------------------------------------------------------------
// No timer is due
// ---------------------------------------------------------------------------------------------------------------------

/// Every period of a timer is a millisecond or more.
proof fn lemma_base(x: SpecPathRtt, mad: u64, k: PacketKind)
    ensures
        rtt_base(x, mad, k) >= 1000,
{
}

/// The response's packet is still outstanding when the response is out: neither acknowledged nor lost.
proof fn lemma_resp_outstanding(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        outstanding(hist(r), r.cfg, life(r), upto(r, 15), pkt_of(r.t3, r.from, o_resp(r))),
{
    lemma_discarded(r, 15);
    lemma_opened(r, 15);
}

/// The last 1-RTT packet sent when the response is out is the response's.
proof fn lemma_last_one_rtt(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        last_eliciting(hist(r), r.cfg, life(r), upto(r, 15), packets(r, 15), PacketKind::OneRtt) == Some(pkt_of(r.t3, r.from, o_resp(r))),
{
    hide(outstanding);
    let xs = packets(r, 15);
    lemma_resp_outstanding(r);
    assert(xs.last() == pkt_of(r.t3, r.from, o_resp(r)));
    lemma_stream_elicits(o_resp(r).frames);
    lemma_newest(hist(r), r.cfg, life(r), upto(r, 15), xs, PacketKind::OneRtt);
}

/// Only the 1-RTT packets count then.
proof fn lemma_last(r: Run, k: PacketKind)
    requires
        calm_run(r),
        r.short,
    ensures
        last_eliciting(hist(r), r.cfg, life(r), upto(r, 15), pkts(hist(r), upto(r, 15)), k) matches Some(x) ==> x.time == r.t3,
{
    lemma_packets(r, 15);
    if k is OneRtt {
        lemma_last_one_rtt(r);
    } else {
        lemma_discarded(r, 15);
        lemma_none_left(hist(r), r.cfg, life(r), upto(r, 15), packets(r, 15), k);
    }
}

/// A packet with a STREAM frame second elicits an acknowledgement.
pub proof fn lemma_stream_elicits(fs: Seq<SpecFrame>)
    requires
        fs.len() == 2,
        fs[1] is Stream,
    ensures
        eliciting(fs),
{
    let x: u64 = if fs[1]->Stream_offset > 0 { 4 } else { 0 };
    let y: u64 = if fs[1]->Stream_fin { 1 } else { 0 };
    assert(8 <= (8u64 | x | 2 | y) <= 15) by (bit_vector)
        requires
            x == 0 || x == 4,
            y == 0 || y == 1,
    ;
    assert(quic::payload::ack_eliciting(spec_frame_type(fs[1])));
}

/// The last of `xs`, if it is outstanding and elicits an ACK, is the last that does.
pub proof fn lemma_newest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, k: PacketKind)
    requires
        xs.len() > 0,
        xs.last().k == k && xs.last().eliciting,
        outstanding(h, cfg, l, a, xs.last()),
    ensures
        last_eliciting(h, cfg, l, a, xs, k) == Some(xs.last()),
{
}

proof fn lemma_none_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, k: PacketKind)
    requires
        discarded(h, cfg, l, a, k),
    ensures
        last_eliciting(h, cfg, l, a, xs, k) is None,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_none_left(h, cfg, l, a, xs.drop_last(), k);
    }
}

/// No probe timeout.
proof fn lemma_no_pto(r: Run, k: PacketKind, t: int)
    requires
        calm_run(r),
        r.short,
        pto_at(hist(r), r.cfg, life(r), upto(r, 15), k) == Some(t),
    ensures
        nap(r) <= t,
{
    let (h, a) = (hist(r), upto(r, 15));
    lemma_last(r, k);
    let b = rtt_base(rtt(h, r.cfg, life(r), a, current_path(h, r.cfg, life(r), a)), their_mad(tls(h, r.cfg, life(r), a).1), k);
    let n = pto_count(h, r.cfg, life(r), a);
    lemma_base(rtt(h, r.cfg, life(r), a, current_path(h, r.cfg, life(r), a)), their_mad(tls(h, r.cfg, life(r), a).1), k);
    lemma_pow2_pos(n);
    assert(b * pow2(n) >= 1000) by (nonlinear_arith)
        requires
            b >= 1000,
            pow2(n) >= 1,
    ;
}

/// No packet waits to be declared lost: the one acknowledged is the first of its space.
proof fn lemma_no_loss(r: Run, t: int)
    requires
        calm_run(r),
        r.short,
    ensures
        !lost_at(hist(r), r.cfg, life(r), upto(r, 15), t),
{
    crate::critic::get::settles::lemma_none_waits(r, 15, t);
}

/// No acknowledgement is owed.
proof fn lemma_no_ack_owed(r: Run, i: int)
    requires
        calm_run(r),
        r.short,
        0 <= i < 15,
    ensures
        !unacked(hist(r), r.cfg, life(r), upto(r, 15), i),
{
    lemma_opened(r, 15);
    lemma_discarded(r, 15);
    assert(upto(r, 15)[i] == act(r, i));
    if i == 8 {
        lemma_sent(r, 15);
        lemma_one(0);
        assert(frames_out(hist(r), upto(r, 15))[6] == fr(PacketKind::OneRtt, 1, r.t3, r, o_resp(r).frames[0]));
    }
}

/// An ack-eliciting datagram sent after one was opened is the last activity.
proof fn lemma_sent_active(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 5,
        a.last() is Sent,
        a.last()->Sent_ps.len() == 1,
        eliciting(a.last()->Sent_ps[0].frames),
        a[a.len() - 2] is Acked && a[a.len() - 3] is Reply && a[a.len() - 4] is Read && a[a.len() - 5] is Read,
        a[a.len() - 6] is Opened,
    ensures
        last_active(h, a) == ev_now(h[a.last()->Sent_at]),
{
    let q = a.drop_last();
    assert(q.last() == a[a.len() - 2]);
    let (q1, q2, q3) = (q.drop_last(), q.drop_last().drop_last(), q.drop_last().drop_last().drop_last());
    assert(q1.last() == a[a.len() - 3] && q2.last() == a[a.len() - 4] && q3.last() == a[a.len() - 5]);
    let q4 = q3.drop_last();
    assert(q4.last() == a[a.len() - 6]);
    assert(!eliciting_since(q4));
    assert(!eliciting_since(q3));
    assert(!eliciting_since(q2));
    assert(!eliciting_since(q1));
    assert(!eliciting_since(q));
}

pub proof fn lemma_active(r: Run)
    ensures
        last_active(hist(r), upto(r, 15)) == r.t3,
{
    let a = upto(r, 15);
    lemma_event(r);
    assert(a[13] == act(r, 13) && a[12] == act(r, 12) && a[11] == act(r, 11) && a[10] == act(r, 10) && a[9] == act(r, 9) && a[8] == act(r, 8));
    assert(act(r, 13)->Sent_ps[0] == o_resp(r));
    lemma_stream_elicits(o_resp(r).frames);
    assert(a.last() == act(r, 14));
    lemma_sent_active(hist(r), a.drop_last());
}

/// An idle timeout is a millisecond or more after the last activity.
proof fn lemma_idle_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        idle_at(h, cfg, l, a, true) == Some(t),
    ensures
        last_active(h, a) + 1000 <= t,
{
}

/// The idle timer started when the response went.
proof fn lemma_not_idle(r: Run, t: int)
    requires
        calm_run(r),
        r.short,
        idle_at(hist(r), r.cfg, life(r), upto(r, 15), true) == Some(t),
    ensures
        nap(r) <= t,
{
    lemma_active(r);
    lemma_idle_late(hist(r), r.cfg, life(r), upto(r, 15), t);
}

/// `u` is no later than the two timers that run once the response is out: its probe timeout and the idle timeout.
pub open spec fn in_time(r: Run, u: u64) -> bool {
    &&& pto_at(hist(r), r.cfg, life(r), upto(r, 15), PacketKind::OneRtt) matches Some(t) ==> u <= t
    &&& idle_at(hist(r), r.cfg, life(r), upto(r, 15), true) matches Some(t) ==> u <= t
}

/// A millisecond is.
proof fn lemma_nap_in_time(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        in_time(r, nap(r)),
{
    if let Some(t) = pto_at(hist(r), r.cfg, life(r), upto(r, 15), PacketKind::OneRtt) {
        lemma_no_pto(r, PacketKind::OneRtt, t);
    }
    if let Some(t) = idle_at(hist(r), r.cfg, life(r), upto(r, 15), true) {
        lemma_not_idle(r, t);
    }
}

/// No challenge went out, so none is to be given up.
proof fn lemma_none_fails(r: Run, t: int)
    requires
        calm_run(r),
        r.short,
    ensures
        !fails_at(hist(r), r.cfg, life(r), upto(r, 15), t),
{
    lemma_unchallenged(r, 15);
}

/// No other timer runs.
proof fn lemma_wakes(r: Run, u: u64)
    requires
        calm_run(r),
        r.short,
        in_time(r, u),
    ensures
        forall|t: int| #[trigger] due_at(hist(r), r.cfg, life(r), upto(r, 15), t) ==> u <= t,
{
    let (h, l, a) = (hist(r), life(r), upto(r, 15));
    lemma_calm(r, 15);
    assert forall|t: int| #[trigger] due_at(h, r.cfg, l, a, t) implies u <= t by {
        lemma_no_loss(r, t);
        lemma_none_fails(r, t);
        if idle_at(h, r.cfg, l, a, true) == Some(t) {
        } else if exists|i: int| 0 <= i < a.len() && #[trigger] unacked(h, r.cfg, l, a, i) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] unacked(h, r.cfg, l, a, i);
            lemma_no_ack_owed(r, i);
        } else {
            let k = choose|k: PacketKind| #[trigger] pto_at(h, r.cfg, l, a, k) == Some(t);
            if !(k is OneRtt) {
                lemma_discarded(r, 15);
                lemma_none_left(h, r.cfg, l, a, pkts(h, a), k);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// Everything received is used
// ---------------------------------------------------------------------------------------------------------------------

/// TLS has all it was sent.
proof fn lemma_all_fed(r: Run, lv: Level)
    requires
        calm_run(r),
        r.short,
    ensures
        tls_fed(upto(r, 15), lv) == in_order_of(crypto_chunks(frames_in(hist(r), upto(r, 15)), kind_at(lv))).len(),
{
    lemma_got(r, 15);
    let g = got(r, 15);
    reveal_with_fuel(crypto_chunks, 7);
    lemma_fed_so_far(r, 15, lv);
    let e = Seq::<(nat, Seq<u8>)>::empty();
    let c = crypto_chunks(g, kind_at(lv));
    assert(g.len() == 6);
    match lv {
        Level::Initial => {
            assert(c =~= e.push((0nat, r.ch)));
            lemma_one_chunk(r.ch);
        },
        Level::Handshake => {
            assert(c =~= e.push((0nat, r.fin)));
            lemma_one_chunk(r.fin);
        },
        _ => {
            assert(c =~= e);
            lemma_nothing();
        },
    }
}

proof fn lemma_fed_so_far(r: Run, n: nat, lv: Level)
    requires
        n <= 17,
    ensures
        tls_fed(upto(r, n), lv) == match lv {
            Level::Initial => if n >= 2 { r.ch.len() } else { 0 },
            Level::Handshake => if n >= 6 { r.fin.len() } else { 0 },
            _ => 0,
        },
    decreases n,
{
    if n > 0 {
        lemma_upto(r, (n - 1) as nat);
        lemma_fed_so_far(r, (n - 1) as nat, lv);
        lemma_each(n - 1);
    }
}

/// No chunk, no bytes.
proof fn lemma_nothing()
    ensures
        in_order_of(Seq::empty()) == Seq::<u8>::empty(),
{
    let e = Seq::<(nat, Seq<u8>)>::empty();
    lemma_one_chunk(Seq::empty());
    quic::reassembly::lemma_received_push(e, 0, Seq::empty());
    assert(e.push((0nat, Seq::<u8>::empty())).drop_last() =~= e);
    assert(quic::reassembly::rfc_received(e.push((0nat, Seq::<u8>::empty()))) =~= quic::reassembly::rfc_received(e));
}

/// The client sent on no stream but the request's and its control stream.
proof fn lemma_other_streams(r: Run, id: u64)
    requires
        calm_run(r),
        r.short,
        id != 0 && id != 2,
    ensures
        bytes_in(got(r, 15), id) == Seq::<u8>::empty(),
        high(got(r, 15), id) == 0,
        forall|n: nat| !#[trigger] final_size(got(r, 15), id, n),
        forall|n: nat| !#[trigger] ended_at(got(r, 15), id, n),
{
    let g = got(r, 15);
    assert(g.len() == 6);
    reveal_with_fuel(stream_chunks, 7);
    reveal_with_fuel(high, 7);
    assert(stream_chunks(g, id) =~= Seq::empty());
    lemma_nothing();
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f matches SpecFrame::Stream { stream_id, .. } && stream_id == id) && !(
    g[i].f is ResetStream) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
}

proof fn lemma_all_read(r: Run, id: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        h3_read(upto(r, 15), id).0 == bytes_in(frames_in(hist(r), upto(r, 15)), id).len(),
        ended_at(frames_in(hist(r), upto(r, 15)), id, h3_read(upto(r, 15), id).0) ==> h3_read(upto(r, 15), id).1,
{
    lemma_got(r, 15);
    lemma_read(r, 15);
    lemma_req_bytes(r, 15);
    lemma_ctrl_bytes(r, 15);
    if id == 2 {
        let g = got(r, 15);
        assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f matches SpecFrame::Stream { stream_id, fin, .. } && stream_id == 2 && fin) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
        }
    } else if id != 0 {
        lemma_other_streams(r, id);
    }
}

/// Nothing read asks for nothing.
proof fn lemma_unasked(cfg: SpecConfig)
    ensures
        reply_to(cfg, Seq::empty()) is None,
        h3::request::rfc_request_stream(Seq::empty(), false).1 is None,
{
    let b = Seq::<u8>::empty();
    assert(h3::frame::rfc_frame_header(b) is None);
}

/// The request has its response, and the control stream is open.
proof fn lemma_get_answered(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        answered(hist(r), r.cfg, life(r), upto(r, 15), 0),
{
    lemma_got(r, 15);
    lemma_read(r, 15);
    assert(upto(r, 15)[11] == act(r, 11));
    reveal(http_good);
}

#[verifier::spinoff_prover]
proof fn lemma_others_unasked(r: Run, id: u64)
    requires
        calm_run(r),
        r.short,
        id != 0,
    ensures
        owed_reply(hist(r), r.cfg, upto(r, 15), id) is None,
{
    if id % 4 == 0 {
        lemma_got(r, 15);
        lemma_read(r, 15);
        lemma_other_streams(r, id);
        assert(Seq::<u8>::empty().take(0) =~= Seq::<u8>::empty());
        lemma_unasked(r.cfg);
    }
}

proof fn lemma_control_answered(r: Run)
    ensures
        answered(hist(r), r.cfg, life(r), upto(r, 15), 3),
{
    let gs = Seq::<u64>::empty();
    assert(goaway_frames(gs) =~= Seq::empty());
    assert(ctrl_preamble() + goaway_frames(gs) =~= ctrl_preamble());
    assert(nonincreasing(gs));
}

proof fn lemma_all_answered(r: Run, id: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        owed_reply(hist(r), r.cfg, upto(r, 15), id) is Some ==> answered(hist(r), r.cfg, life(r), upto(r, 15), id),
        answered(hist(r), r.cfg, life(r), upto(r, 15), 3),
{
    lemma_control_answered(r);
    if id == 0 {
        lemma_get_answered(r);
    } else {
        lemma_others_unasked(r, id);
    }
}

/// Every packet acknowledged is counted: HANDSHAKE_DONE's.
proof fn lemma_acks_used(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        forall|i: int| 0 <= i < pkts(hist(r), upto(r, 15)).len() ==> !uncounted(
            hist(r),
            r.cfg,
            life(r),
            upto(r, 15),
            #[trigger] pkts(hist(r), upto(r, 15))[i],
        ),
{
    lemma_opened(r, 15);
    assert(upto(r, 15)[12] == act(r, 12) && upto(r, 15)[14] == act(r, 14));
    assert(is_counted(upto(r, 15), PacketKind::OneRtt, 0));
}

/// No probe is owed.
proof fn lemma_no_probe(r: Run, n: nat, k: PacketKind)
    requires
        n <= 16,
    ensures
        !owes_probe(upto(r, n), k),
    decreases n,
{
    if n > 0 {
        lemma_upto(r, (n - 1) as nat);
        lemma_no_probe(r, (n - 1) as nat, k);
        lemma_each(n - 1);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// Nothing that may go is kept
// ---------------------------------------------------------------------------------------------------------------------

/// Frame `i` sent carries what is looked for.
proof fn lemma_carried(r: Run, i: int, carries: spec_fn(Fr) -> bool)
    requires
        r.p.kind is Initial,
        r.short,
        0 <= i < sent(r, 15).len(),
        carries(sent(r, 15)[i]),
    ensures
        carried_by(hist(r), upto(r, 15), carries),
{
    lemma_sent(r, 15);
    lemma_opened(r, 15);
}

/// Every byte of the two streams went, and the response's end.
proof fn lemma_streams_out(r: Run, id: u64, o: nat)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_stream(hist(r), r.cfg, upto(r, 15), life(r), id, o),
{
    reveal(owes_stream);
    let c = |x: Fr| x.f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && offset <= o && (o < offset + data.len() || fin
        && o == offset + data.len());
    let s = sent(r, 15);
    assert(s[4].f == o_done(r).frames[1] && s[7].f == o_resp(r).frames[1]);
    if id == 3 && o < ctrl_preamble().len() {
        lemma_carried(r, 4, c);
    } else if id == 0 && o <= r.resp.len() {
        lemma_carried(r, 7, c);
    }
}

proof fn lemma_crypto_out(r: Run, k: PacketKind, o: nat)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_crypto(hist(r), r.cfg, life(r), upto(r, 15), k, o),
{
    lemma_discarded(r, 15);
    lemma_tls(r, 15);
    reveal(events_good);
}

proof fn lemma_done_out(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_done(hist(r), r.cfg, life(r), upto(r, 15)),
{
    let c = |x: Fr| x.f is HandshakeDone;
    assert(sent(r, 15)[3].f == o_done(r).frames[0]);
    lemma_carried(r, 3, c);
}

/// The client asked for nothing else.
proof fn lemma_plain_frames(r: Run)
    requires
        calm_run(r),
    ensures
        forall|i: int| 0 <= i < got(r, 15).len() ==> (#[trigger] got(r, 15)[i]).f is Crypto || got(r, 15)[i].f is Ack || got(r, 15)[i].f is Ping || got(
            r,
            15,
        )[i].f is Stream,
{
    let g = got(r, 15);
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).f is Crypto || g[i].f is Ack || g[i].f is Ping || g[i].f is Stream by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
}

proof fn lemma_absent(fs: Seq<Fr>, f: SpecFrame)
    requires
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).f != f,
    ensures
        times_in(fs, f) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies (#[trigger] fs.drop_last()[i]).f != f by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_absent(fs.drop_last(), f);
    }
}

/// The response's end went, so its stream is owed no reset.
proof fn lemma_no_reset_answered(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_reset(hist(r), r.cfg, life(r), upto(r, 15), 0),
{
    lemma_sent(r, 15);
    let s = sent(r, 15);
    assert(s[7].f == o_resp(r).frames[1]);
    assert(ended_at(s, 0, r.resp.len()));
    assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is ResetStream) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
    assert(!reset_by(s, 0));
}

/// Nor is another request's, which the client neither reset nor asked us to stop.
#[verifier::spinoff_prover]
proof fn lemma_no_reset_other(r: Run, id: u64)
    requires
        calm_run(r),
        r.short,
        id % 4 == 0 && id != 0,
    ensures
        !owes_reset(hist(r), r.cfg, life(r), upto(r, 15), id),
{
    lemma_got(r, 15);
    lemma_plain_frames(r);
    lemma_read(r, 15);
    lemma_other_streams(r, id);
    assert(Seq::<u8>::empty().take(0) =~= Seq::<u8>::empty());
    lemma_unasked(r.cfg);
    assert forall|c: u64| #[trigger] times_in(got(r, 15), SpecFrame::StopSending { stream_id: id, error_code: c }) == 0 by {
        lemma_absent(got(r, 15), SpecFrame::StopSending { stream_id: id, error_code: c });
    }
}

/// No reset is owed, nor asked for.
proof fn lemma_no_reset(r: Run, id: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_reset(hist(r), r.cfg, life(r), upto(r, 15), id),
{
    if id == 0 {
        lemma_no_reset_answered(r);
    } else if id % 4 == 0 {
        lemma_no_reset_other(r, id);
    }
}

proof fn lemma_no_retire(r: Run, seq: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_retire(hist(r), r.cfg, upto(r, 15), seq),
{
    lemma_got(r, 15);
    lemma_plain_frames(r);
}

/// The client has credit left: on the connection,
proof fn lemma_no_data_owed(r: Run, n: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_data(hist(r), r.cfg, upto(r, 15), n),
{
    lemma_got(r, 15);
    lemma_limits(kept_out(hist(r), upto(r, 15)), 0, r.cfg.params@.initial_max_data);
    lemma_high_all(r);
}

/// on each stream,
proof fn lemma_no_stream_data_owed(r: Run, id: u64, n: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_stream_data(hist(r), r.cfg, upto(r, 15), id, n),
{
    let g = got(r, 15);
    lemma_got(r, 15);
    if id == 0 {
        assert(g[4].f == c_get(r).frames[1]);
        assert(final_size(g, 0, r.req.len()));
    } else if id == 2 {
        lemma_ctrl_bytes(r, 15);
        lemma_limits(kept_out(hist(r), upto(r, 15)), 2, r.cfg.params@.initial_max_stream_data_uni);
    } else {
        lemma_other_streams(r, id);
    }
}

/// and for more requests.
proof fn lemma_no_streams_owed(r: Run, l: Life, n: u64)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_streams(hist(r), r.cfg, l, upto(r, 15), n),
{
    lemma_got(r, 15);
    lemma_limits(kept_out(hist(r), upto(r, 15)), 0, r.cfg.params@.initial_max_streams_bidi);
    let g = got(r, 15);
    assert(g.len() == 6);
    assert forall|i: int| 0 <= i < g.len() implies !(stream_of((#[trigger] g[i]).f) matches Some(x) && x % 4 == 0 && x >= 4) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    if n == max_streams(kept_out(hist(r), upto(r, 15)), true, r.cfg.params@.initial_max_streams_bidi) && n < vstd::arithmetic::power2::pow2(60) {
        vstd::arithmetic::power2::lemma2_to64_rest();
        assert(n >= 2 && (4 * (n - 1)) as u64 >= 4);
    }
}

/// We stopped no stream.
proof fn lemma_no_stop(r: Run, id: u64)
    requires
        r.p.kind is Initial,
        r.short,
    ensures
        !owes_stop(hist(r), upto(r, 15), id),
{
    lemma_sent(r, 15);
    let s = sent(r, 15);
    assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is StopSending) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
}

/// A number issued stays issued.
proof fn lemma_issued(s: Seq<Fr>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        seqs_issued(s).contains(0),
        s[i].f matches SpecFrame::NewConnectionId { seq, .. } ==> seqs_issued(s).contains(seq),
        seqs_issued(s).finite(),
    decreases s.len(),
{
    if s.len() > 1 {
        if i < s.len() - 1 {
            assert(s.drop_last()[i] == s[i]);
            lemma_issued(s.drop_last(), i);
        } else {
            lemma_issued(s.drop_last(), 0);
        }
    } else {
        assert(seqs_issued(s.drop_last()) == set![0u64]);
    }
}

/// A frame of a packet not missing is among those kept.
proof fn lemma_kept(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i < frames_out(h, a).len(),
        !missing(h, a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        kept_out(h, a).contains(frames_out(h, a)[i]),
{
    let x = frames_out(h, a)[i];
    assert(frames_out(h, a).contains(x));
    frames_out(h, a).lemma_filter_contains_rev(|x: Fr| !missing(h, a, x.k, x.pn), x);
}

/// Both IDs we issued stay so: no packet is lost, and the client retired none.
proof fn lemma_both_issued(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        our_seqs(kept_out(hist(r), upto(r, 15)), got(r, 15)).contains(0),
        our_seqs(kept_out(hist(r), upto(r, 15)), got(r, 15)).contains(1),
{
    let (h, a) = (hist(r), upto(r, 15));
    let s = kept_out(h, a);
    let x = sent(r, 15)[5];
    lemma_sent(r, 15);
    lemma_opened(r, 15);
    lemma_plain_frames(r);
    assert(x.f == spare(r));
    assert(frames_out(h, a)[5] == x);
    assert(!missing(h, a, x.k, x.pn));
    lemma_kept(h, a, 5);
    let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
    lemma_issued(s, i);
}

proof fn lemma_two_in(y: Set<u64>)
    requires
        y.contains(0) && y.contains(1),
        y.finite(),
    ensures
        y.len() >= 2,
{
    assert(set![0u64, 1].subset_of(y));
    assert(set![0u64, 1].len() == 2);
    vstd::set_lib::lemma_len_subset(set![0u64, 1], y);
}

/// The client has the two IDs it allows.
proof fn lemma_no_id_owed(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_id(hist(r), r.cfg, life(r), upto(r, 15)),
{
    lemma_got(r, 15);
    lemma_complete(r, 15);
    lemma_tls(r, 15);
    lemma_both_issued(r);
    lemma_two_in(our_seqs(kept_out(hist(r), upto(r, 15)), got(r, 15)));
}

/// The client never moved, so it left no address.
proof fn lemma_left_none(r: Run, x: Addr)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_left(hist(r), r.cfg, life(r), upto(r, 15), x),
{
    let (h, a) = (hist(r), upto(r, 15));
    assert forall|m: int| !#[trigger] left_by(h, r.cfg, life(r), a, m, x) by {
        if 0 < m < 15 {
            lemma_take(r, m as nat, 15);
            lemma_take(r, (m + 1) as nat, 15);
            lemma_path(r, m as nat);
            lemma_path(r, (m + 1) as nat);
        }
    }
}

/// No path was validated by a challenge.
proof fn lemma_none_wide(r: Run, x: Addr)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_wide(hist(r), r.cfg, life(r), upto(r, 15), x),
{
    lemma_unchallenged(r, 15);
    reveal(owes_wide);
}

/// All the client sent is its request and its control stream.
proof fn lemma_high_all(r: Run)
    requires
        calm_run(r),
    ensures
        high_all(got(r, 15)) == 3 + r.req.len(),
{
    let g = got(r, 15);
    let q = got(r, 8).push(got(r, 12)[3]);
    lemma_no_data(r);
    let g1 = g.drop_last();
    assert(g1.drop_last() =~= q);
    assert(g.last().f == one(0));
    assert(g1.last().f == c_get(r).frames[1]);
    assert(high_all(g1) == 3 + r.req.len());
}

/// No packet of the client's challenges.
proof fn lemma_no_echo(r: Run, n: int, x: Seq<u8>)
    requires
        calm_run(r),
        r.short,
    ensures
        !owes_echo(hist(r), upto(r, 15), n, x),
{
    lemma_opened(r, 15);
    if 0 <= n < 15 {
        let a = upto(r, 15);
        lemma_each(n);
        assert(a[n] == act(r, n));
        if a[n] is Opened {
            let fs = a[n]->Opened_p.frames;
            assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]) is PathChallenge) by {
                assert(i == 0 || i == 1 || i == 2);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// The clause
// ---------------------------------------------------------------------------------------------------------------------

/// What was received is used.
#[verifier::opaque]
spec fn used(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let g = frames_in(h, a);
    &&& forall|lv: Level| #[trigger] tls_fed(a, lv) == in_order_of(crypto_chunks(g, kind_at(lv))).len()
    &&& forall|id: u64| (#[trigger] h3_read(a, id)).0 == bytes_in(g, id).len() && (ended_at(g, id, h3_read(a, id).0) ==> h3_read(a, id).1)
    &&& forall|i: int| 0 <= i < pkts(h, a).len() ==> !uncounted(h, cfg, l, a, #[trigger] pkts(h, a)[i])
    &&& forall|to: Addr, i: int, j: int| !#[trigger] persistent_seen(h, cfg, l, a, to, i, j)
    &&& forall|id: u64| (#[trigger] owed_reply(h, cfg, a, id)) is Some ==> answered(h, cfg, l, a, id)
    &&& forall|k: PacketKind| !#[trigger] owes_probe(a, k)
    &&& answered(h, cfg, l, a, 3)
}

/// Nothing is kept.
#[verifier::opaque]
spec fn all_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& forall|id: u64, o: nat| !#[trigger] owes_stream(h, cfg, a, l, id, o)
    &&& forall|k: PacketKind, o: nat| !#[trigger] owes_crypto(h, cfg, l, a, k, o)
    &&& !owes_done(h, cfg, l, a)
    &&& !owes_challenge(h, cfg, l, a)
    &&& forall|x: Addr| !#[trigger] owes_wide(h, cfg, l, a, x)
    &&& forall|id: u64| !#[trigger] owes_reset(h, cfg, l, a, id)
    &&& forall|seq: u64| !#[trigger] owes_retire(h, cfg, a, seq)
    &&& forall|x: Addr| !#[trigger] owes_left(h, cfg, l, a, x)
    &&& forall|id: u64| !#[trigger] owes_stop(h, a, id)
    &&& !owes_id(h, cfg, l, a)
    &&& forall|n: u64| !#[trigger] owes_data(h, cfg, a, n)
    &&& forall|id: u64, n: u64| !#[trigger] owes_stream_data(h, cfg, a, id, n)
    &&& forall|n: u64| !#[trigger] owes_streams(h, cfg, l, a, n)
    &&& forall|n: int, x: Seq<u8>| !#[trigger] owes_echo(h, a, n, x)
}

/// Without a loss there is no persistent congestion.
proof fn lemma_none_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int)
    requires
        forall|m: int| 0 <= m < a.len() ==> !((#[trigger] a[m]) is Lost),
    ensures
        !persistent_seen(h, cfg, l, a, to, i, j),
{
    assert forall|n: int| 0 < n <= a.len() implies !#[trigger] persistent_judged(h, cfg, l, a.take(n), to, i, j) by {
        let b = a.take(n);
        assert forall|m: int| 0 <= m < b.len() implies !((#[trigger] b[m]) is Lost) by {
            assert(b[m] == a[m]);
        }
        lemma_none_lost(h, cfg, l, b, to, i, j);
    }
}

proof fn lemma_none_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, i: int, j: int)
    requires
        forall|m: int| 0 <= m < b.len() ==> !((#[trigger] b[m]) is Lost),
    ensures
        !persistent_judged(h, cfg, l, b, to, i, j),
{
}

proof fn lemma_used(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        used(hist(r), r.cfg, life(r), upto(r, 15)),
{
    let (h, l, a) = (hist(r), life(r), upto(r, 15));
    reveal(used);
    assert forall|lv: Level| #[trigger] tls_fed(a, lv) == in_order_of(crypto_chunks(frames_in(h, a), kind_at(lv))).len() by {
        lemma_all_fed(r, lv);
    }
    assert forall|id: u64| (#[trigger] h3_read(a, id)).0 == bytes_in(frames_in(h, a), id).len() && (ended_at(frames_in(h, a), id, h3_read(a, id).0)
        ==> h3_read(a, id).1) by {
        lemma_all_read(r, id);
    }
    lemma_acks_used(r);
    assert forall|to: Addr, i: int, j: int| !#[trigger] persistent_seen(h, r.cfg, l, a, to, i, j) by {
        lemma_opened(r, 15);
        lemma_none_judged(h, r.cfg, l, a, to, i, j);
    }
    assert forall|id: u64| (#[trigger] owed_reply(h, r.cfg, a, id)) is Some implies answered(h, r.cfg, l, a, id) by {
        lemma_all_answered(r, id);
    }
    lemma_all_answered(r, 3);
    assert forall|k: PacketKind| !#[trigger] owes_probe(a, k) by {
        lemma_no_probe(r, 15, k);
    }
}

proof fn lemma_all_out(r: Run)
    requires
        calm_run(r),
        r.short,
    ensures
        all_out(hist(r), r.cfg, life(r), upto(r, 15)),
{
    let (h, l, a) = (hist(r), life(r), upto(r, 15));
    reveal(all_out);
    assert forall|id: u64, o: nat| !#[trigger] owes_stream(h, r.cfg, a, l, id, o) by {
        lemma_streams_out(r, id, o);
    }
    assert forall|k: PacketKind, o: nat| !#[trigger] owes_crypto(h, r.cfg, l, a, k, o) by {
        lemma_crypto_out(r, k, o);
    }
    lemma_done_out(r);
    lemma_path(r, 15);
    lemma_validated(r, 15);
    assert forall|x: Addr| !#[trigger] owes_wide(h, r.cfg, l, a, x) by {
        lemma_none_wide(r, x);
    }
    assert forall|id: u64| !#[trigger] owes_reset(h, r.cfg, l, a, id) by {
        lemma_no_reset(r, id);
    }
    assert forall|seq: u64| !#[trigger] owes_retire(h, r.cfg, a, seq) by {
        lemma_no_retire(r, seq);
    }
    assert forall|x: Addr| !#[trigger] owes_left(h, r.cfg, l, a, x) by {
        lemma_left_none(r, x);
    }
    assert forall|id: u64| !#[trigger] owes_stop(h, a, id) by {
        lemma_no_stop(r, id);
    }
    lemma_no_id_owed(r);
    assert forall|n: u64| !#[trigger] owes_data(h, r.cfg, a, n) by {
        lemma_no_data_owed(r, n);
    }
    assert forall|id: u64, n: u64| !#[trigger] owes_stream_data(h, r.cfg, a, id, n) by {
        lemma_no_stream_data_owed(r, id, n);
    }
    assert forall|n: u64| !#[trigger] owes_streams(h, r.cfg, l, a, n) by {
        lemma_no_streams_owed(r, l, n);
    }
    assert forall|n: int, x: Seq<u8>| !#[trigger] owes_echo(h, a, n, x) by {
        lemma_no_echo(r, n, x);
    }
}

/// No timer, and no close.
proof fn lemma_no_wake(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64, d: Duty)
    requires
        forall|t: int| #[trigger] due_at(h, cfg, l, a, t) ==> u <= t,
        !must_close(h, cfg, l, a),
        d is Wake || d is Close,
    ensures
        !owing(h, cfg, l, a, Some(u), d),
{
    reveal(owing);
}

/// Nothing received is unused.
proof fn lemma_no_unused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64, d: Duty)
    requires
        used(h, cfg, l, a),
        d is Tls || d is Read || d is Fin || d is Settle || d is Persist || d is Reply || d is Control || d is Probe,
    ensures
        !owing(h, cfg, l, a, Some(u), d),
{
    reveal(owing);
    reveal(used);
}

/// Nothing is kept.
proof fn lemma_no_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64, d: Duty)
    requires
        all_out(h, cfg, l, a),
        d is Stream || d is Crypto || d is Done || d is Challenge || d is Reset || d is Retire || d is Echo || d is Stop || d is NewId || d is Data
            || d is StreamData || d is Streams,
    ensures
        !owing(h, cfg, l, a, Some(u), d),
{
    reveal(owing);
    reveal(all_out);
}

/// `asleep_ok` from `owing`.
proof fn lemma_no_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64)
    requires
        forall|d: Duty| !#[trigger] owing(h, cfg, l, a, Some(u), d),
    ensures
        sleeps_ok(h, cfg, l, a, Some(u)),
{
    reveal(sleeps_ok);
    assert forall|d: Duty| !#[trigger] owes(h, cfg, l, a, Some(u), d) by {
        assert(!owing(h, cfg, l, a, Some(u), d));
        reveal(owing);
    }
}

/// `asleep_ok` from its clauses.
proof fn lemma_sleeps_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64)
    requires
        forall|t: int| #[trigger] due_at(h, cfg, l, a, t) ==> u <= t,
        !must_close(h, cfg, l, a),
        used(h, cfg, l, a),
        all_out(h, cfg, l, a),
    ensures
        sleeps_ok(h, cfg, l, a, Some(u)),
{
    assert forall|d: Duty| !#[trigger] owing(h, cfg, l, a, Some(u), d) by {
        if d is Wake || d is Close {
            lemma_no_wake(h, cfg, l, a, u, d);
        } else if d is Tls || d is Read || d is Fin || d is Settle || d is Persist || d is Reply || d is Control || d is Probe {
            lemma_no_unused(h, cfg, l, a, u, d);
        } else {
            lemma_no_kept(h, cfg, l, a, u, d);
        }
    }
    lemma_no_debt(h, cfg, l, a, u);
}

/// Once the response is out the server may wait for a datagram.
pub proof fn lemma_asleep(r: Run)
    requires
        calm_run(r),
        !r.short,
    ensures
        sleeps_ok(hist(r).take(13 + z(r)), r.cfg, life(r), upto(r, 15), Some(nap(r))),
{
    lemma_cut(r);
    lemma_nap_in_time(cut(r));
    lemma_asleep_until(r, nap(r));
}

/// It may wait up to the very time its probe timeout or its idle timeout expires, and no clause wants it up before.
pub proof fn lemma_asleep_until(r: Run, u: u64)
    requires
        calm_run(r),
        !r.short,
        in_time(cut(r), u),
    ensures
        sleeps_ok(hist(r).take(13 + z(r)), r.cfg, life(r), upto(r, 15), Some(u)),
{
    let q = cut(r);
    lemma_cut(r);
    lemma_wakes(q, u);
    lemma_calm(q, 15);
    lemma_used(q);
    lemma_all_out(q);
    lemma_sleeps_is(hist(q), q.cfg, life(q), upto(q, 15), u);
}

/// The cut run is the same run as far as it goes.
proof fn lemma_cut(r: Run)
    requires
        calm_run(r),
        !r.short,
    ensures
        calm_run(cut(r)),
        hist(cut(r)) == hist(r).take(13 + z(r)),
        life(cut(r)) == life(r),
        upto(cut(r), 15) == upto(r, 15),
{
    let q = cut(r);
    assert(tp_of(q) == tp_of(r)) by {
        reveal(tp_of);
    }
    assert(hist(q) =~= hist(r).take(13 + z(r)));
    assert(upto(q, ends(q)) =~= upto(r, ends(r)));
    assert(upto(q, 15) =~= upto(r, 15));
    lemma_cut_tls(r);
    lemma_cut_events(r);
    lemma_cut_http(r);
}

proof fn lemma_cut_tls(r: Run)
    ensures
        tls_good(cut(r)) == tls_good(r),
        ours_wf(cut(r)) == ours_wf(r),
{
    let q = cut(r);
    assert(our_tp(q) == our_tp(r));
    reveal(tp_of);
    reveal(tls_good);
    reveal(ours_wf);
}

proof fn lemma_cut_events(r: Run)
    ensures
        events_good(cut(r)) == events_good(r),
{
    reveal(events_good);
}

proof fn lemma_cut_http(r: Run)
    ensures
        http_good(cut(r)) == http_good(r),
{
    reveal(http_good);
}

} // verus!
