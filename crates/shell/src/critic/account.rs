//! Findings against the master statement (`master.rs`; docs/areas, mastercheck). Each takes an account the statement
//! accepts, or a step of one, to a worse one it accepts too.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, SpecTp};

verus! {

/// MM-1: the server may hang up on any client at any moment, no request answered, for no reason: H3_NO_ERROR is always
/// a reason (`may_close`), and before the handshake is done APPLICATION_ERROR stands for it, so a server that answers
/// every client Initial with a CONNECTION_CLOSE meets clause D.
pub proof fn lemma_hang_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !must_close(h, cfg, l, a),
        closed_by_us(h, a) is None,
    ensures
        close_ok(h, cfg, l, a, PacketKind::OneRtt, true, h3::codes::H3_NO_ERROR),
        close_ok(h, cfg, l, a, PacketKind::Initial, false, APPLICATION_ERROR),
{
    lemma_no_error(h, cfg, l, a);
}

proof fn lemma_no_error(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !must_close(h, cfg, l, a),
        closed_by_us(h, a) is None,
    ensures
        reason_ok(h, cfg, l, a, true, h3::codes::H3_NO_ERROR),
{
    assert(may_close(h, cfg, l, a, true, h3::codes::H3_NO_ERROR));
}

/// MM-2: a connection opened by `x` and dropped at the clock read `h[at]`, once it has been idle long enough, may be
/// silent all its life: every clock read between is left out of the account, which `life_ok` lets a life that is over
/// do, so nothing says what the server owed at any of them. No other datagram of the client need be taken up.
pub proof fn lemma_deaf_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int)
    requires
        deaf(l, at),
        act_ok(h, cfg, l, l.acts.take(0), l.acts[0]),
        0 <= at < h.len(),
        h[at] matches Ev::Clock { slept, .. } && slept is None,
        gone_ok(h, cfg, l, l.acts.take(2)),
    ensures
        life_ok(h, cfg, l),
        forall|b: int| b != at ==> #[trigger] until_tick(l, b) is None,
{
    lemma_deaf_acts(h, cfg, l, at);
    lemma_deaf_ticks(l, at);
    lemma_deaf_waits(h, cfg, l, at);
}

/// `life_ok`'s clauses on clock reads: only the last one is in the account, and it ended no wait.
proof fn lemma_deaf_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int)
    requires
        deaf(l, at),
        h[at] matches Ev::Clock { slept, .. } && slept is None,
    ensures
        forall|i: int, j: int| 0 <= i < j < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> ((
        #[trigger] l.acts[j]) matches Act::Tick { at: b } ==> at < b)),
        forall|b: int| 0 <= b < h.len() ==> ((#[trigger] h[b]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, b)
            matches Some(a) ==> asleep_ok(h.take(b), cfg, l, a, until))),
{
    lemma_deaf_ticks(l, at);
}

/// The whole account of `l` is a packet opened, the clock read `h[at]` and the end.
pub open spec fn deaf(l: Life, at: int) -> bool {
    l.acts.len() == 3 && l.acts[0] is Opened && l.acts[1] == (Act::Tick { at }) && l.acts[2] is Gone
}

proof fn lemma_deaf_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int)
    requires
        deaf(l, at),
        act_ok(h, cfg, l, l.acts.take(0), l.acts[0]),
        0 <= at < h.len(),
        h[at] is Clock,
        gone_ok(h, cfg, l, l.acts.take(2)),
    ensures
        forall|i: int| 0 <= i < l.acts.len() ==> act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        if i == 1 {
            lemma_tick_ok(h, cfg, l, l.acts.take(1), at);
        } else if i == 2 {
            lemma_gone(h, cfg, l, l.acts.take(2));
        }
    }
}

proof fn lemma_tick_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        0 <= at < h.len(),
        h[at] is Clock,
    ensures
        act_ok(h, cfg, l, a, Act::Tick { at }),
{
}

proof fn lemma_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        gone_ok(h, cfg, l, a),
    ensures
        act_ok(h, cfg, l, a, Act::Gone),
{
}

proof fn lemma_deaf_ticks(l: Life, at: int)
    requires
        deaf(l, at),
    ensures
        forall|b: int| b != at ==> #[trigger] until_tick(l, b) is None,
{
}

/// MM-3: `moves` asks a server that never sleeps for an act now and then, and there is always one: HTTP/3 "reads" the
/// nothing that has come on a stream nobody opened. A server that spins for ever and does nothing passes.
pub proof fn lemma_idle_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        id % 2 == 0,
        h3_read(a, id) == (0nat, false),
    ensures
        act_ok(h, cfg, l, a, Act::Read { id, n: 0, fin: false }),
        h3_read(a.push(Act::Read { id, n: 0, fin: false }), id) == (0nat, false),
{
    let b = a.push(Act::Read { id, n: 0, fin: false });
    assert(b.last() == (Act::Read { id, n: 0, fin: false }));
}

/// A packet not lost carries byte `o` of stream `id`, or its end.
pub open spec fn carried(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    carried_by(
        h,
        a,
        |x: Fr| x.f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && offset <= o && (o < offset
            + data.len() || fin && o == offset + data.len()),
    )
}

/// MM-4: a probe timeout obliges the server to send nothing (RFC 9002 §6.2.4: "When a PTO timer expires, a sender MUST
/// send at least one ack-eliciting packet in the packet number space as a probe."): after `Act::Pto` the account is as
/// quiet as before it, all but the timer, which backs off. What was sent and not lost is owed no more than before.
pub proof fn lemma_probe_not_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, id: u64, o: nat)
    requires
        !owes_stream(h, cfg, a, l, id, o),
        carried(h, a, id, o),
    ensures
        pto_count(a.push(Act::Pto { k })) == pto_count(a) + 1,
        frames_out(h, a.push(Act::Pto { k })) == frames_out(h, a),
        !owes_stream(h, cfg, a.push(Act::Pto { k }), l, id, o),
{
    let b = a.push(Act::Pto { k });
    assert(b.drop_last() =~= a);
    assert(b.last() == (Act::Pto { k }));
    assert(frames_out(h, b) == frames_out(h, a));
    let f = |x: Fr| x.f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && offset <= o && (o < offset
        + data.len() || fin && o == offset + data.len());
    let i = choose|i: int| 0 <= i < frames_out(h, a).len() && f(#[trigger] frames_out(h, a)[i]) && !is_lost(a, frames_out(h, a)[i].k,
        frames_out(h, a)[i].pn);
    let x = frames_out(h, a)[i];
    assert(!is_lost(b, x.k, x.pn)) by {
        if is_lost(b, x.k, x.pn) {
            let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Lost { k: k2, pn: q } && k2 == x.k && q == x.pn);
            assert(n < a.len());
            assert(a[n] == b[n]);
        }
    }
    assert(frames_out(h, b)[i] == x && f(x));
}

/// MM-5: the control stream and its SETTINGS are never owed (RFC 9114 §6.2.1: "Each side MUST initiate a single control
/// stream at the beginning of the connection and send its SETTINGS frame as the first frame on this stream"): a server
/// that never opens it owes nothing on it.
pub proof fn lemma_settings_not_owed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, l: Life)
    requires
        !l.out.contains_key(3),
    ensures
        forall|o: nat| !#[trigger] owes_stream(h, cfg, a, l, 3, o),
{
}

/// MM-6: a violation may be met by silence: once something received must end the connection, the server may sleep until
/// the closing period is over, its CONNECTION_CLOSE never sent.
pub proof fn lemma_silent_violation(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, u: u64)
    requires
        must_close(h, cfg, l, a),
        closed_by_us(h, a) is None,
        end_at(h, cfg, l, a) == Some(t),
        u <= t,
    ensures
        asleep_ok(h, cfg, l, a, Some(u)),
{
}

/// MM-6 before that: a datagram whose packets open but break the frame rules may be ignored: `all_opened` speaks of the
/// packets that open to `Ok` only, so no `Act::Refused` is ever due.
pub proof fn lemma_error_ignored(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        forall|off: nat, k: PacketKind, g: nat| (#[trigger] unprotected(h, cfg, l, a, ev_data(h[at]), off, k, g,
            largest_opened(a, k))) is Err,
    ensures
        all_opened(h, cfg, l, a, a, at),
{
}

/// MM-7: the connection ID in our first packets may be a piece of the very bytes TLS makes its key share from: `was_drawn`
/// asks for bytes of some pool, not for the part a connection ID is drawn from, nor for bytes used once.
pub proof fn lemma_secret_on_the_wire(h: Seq<Ev>, r: int, at: int, o: int, p: SpecOutPacket)
    requires
        0 <= r < at,
        h[r] matches Ev::Rand { bytes } && bytes.len() == crate::io::RAND_POOL,
        0 <= o && o + 8 <= tls_rand(h, r).len(),
        p.scid == tls_rand(h, r).subrange(o, o + 8),
        p.frames.len() == 0,
    ensures
        fresh_ok(h, at, p),
{
    let b = ev_rand(h[r]);
    let q = 3 * quic::conn::RAND_LEN as int + o;
    assert(b.subrange(q, q + p.scid.len()) =~= p.scid);
}

/// MM-7: a draw is never used up: IDs, reset tokens and challenges that were fresh once are fresh in any later packet, of
/// this connection or another, so two connections may have the same ID and the same token.
pub proof fn lemma_draw_reused(h: Seq<Ev>, at: int, later: int, p: SpecOutPacket)
    requires
        fresh_ok(h, at, p),
        at <= later,
    ensures
        fresh_ok(h, later, p),
{
    assert forall|x: Seq<u8>| was_drawn(h, at, x) implies #[trigger] was_drawn(h, later, x) by {
        let (q, o) = choose|q: int, o: int| #![trigger ev_rand(h[q]).subrange(o, o + x.len())]
            0 <= q < at && 0 <= o && o + x.len() <= ev_rand(h[q]).len() && ev_rand(h[q]).subrange(o, o + x.len()) == x;
        assert(ev_rand(h[q]).subrange(o, o + x.len()) == x);
    }
}

/// MM-12: the stateless reset token in our transport parameters may be anything, the same for every client: `tp_ok` leaves
/// it out and `fresh_ok` asks only for NEW_CONNECTION_ID's. A client that knows its own token could then reset every
/// other connection (RFC 9000 §10.3: "a 16-byte value that is hard to guess").
pub proof fn lemma_any_reset_token(h: Seq<Ev>, cfg: SpecConfig, l: Life, scid: Seq<u8>, tp: Seq<u8>, token: Option<Seq<u8>>)
    requires
        tp_ok(h, cfg, l, scid),
        rfc_transport_params(tp, false) == Ok::<SpecTp, _>(
            SpecTp { stateless_reset_token: token, ..rfc_transport_params(l.tp, false)->Ok_0 },
        ),
    ensures
        tp_ok(h, cfg, Life { tp, ..l }, scid),
{
}

/// MM-8: a CONNECTION_CLOSE's reason may hold any bytes, the server's private key or another client's data among them.
pub proof fn lemma_any_reason(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, app: bool,
    error_code: u64, frame_type: u64, reason: Seq<u8>, f2: u64, r2: Seq<u8>)
    requires
        frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::ConnectionClose { app, error_code, frame_type, reason }),
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::ConnectionClose { app, error_code, frame_type: f2, reason: r2 }),
{
}

/// MM-8: an ACK may claim any delay (RFC 9000 §13.2.5), so the client's round-trip time is what the server says.
pub proof fn lemma_any_ack_delay(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, x: SpecAck,
    delay: u64)
    requires
        frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::Ack(x)),
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::Ack(SpecAck { delay, ..x })),
{
    let y = SpecAck { delay, ..x };
    assert forall|n: u64| #[trigger] quic::ack::ack_contains(y, n) implies was_opened(a, k, n) by {
        lemma_same_ranges(x, delay, n);
    }
}

proof fn lemma_same_ranges(x: SpecAck, delay: u64, n: u64)
    ensures
        quic::ack::ack_contains(SpecAck { delay, ..x }, n) == quic::ack::ack_contains(x, n),
{
    let y = SpecAck { delay, ..x };
    assert forall|i: int| #[trigger] quic::ack::ack_range(y, i) == quic::ack::ack_range(x, i) by {}
    assert forall|i: int| #[trigger] quic::ack::ack_range(x, i) == quic::ack::ack_range(y, i) by {}
}

/// MM-8: the window may grow on any acknowledgement: `grow` is checked by nothing (RFC 9002 §7.8).
pub proof fn lemma_window_grows_unused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        act_ok(h, cfg, l, a, Act::Acked { k, pn, grow: false }),
    ensures
        act_ok(h, cfg, l, a, Act::Acked { k, pn, grow: true }),
{
}

/// MM-10: `master`'s measurements are anyone's: all zeros meets F and G whatever the server holds and does.
pub proof fn lemma_free_measurements(h: Seq<Ev>)
    ensures
        ({
            let r = Res { conns: Seq::empty(), mem: 0, steps: Seq::new(clocks(h).len(), |i: int| 0nat) };
            mem_bounded(r) && cost_ok(h, r)
        }),
{
}

/// MM-11, the other way round: what the shipped server does and the statement forbids. At its handshake deadline (10 s
/// from accept, quic's `hs_timeout_step`) the server drops an unfinished connection and tells nobody, however lately a
/// packet came. `gone_ok` knows the end of a close and the idle timeout only.
pub proof fn lemma_handshake_deadline_forbidden(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        end_at(h, cfg, l, a) is None,
        idle_at(h, cfg, l, a) matches Some(t) ==> time_of(h, a) < t,
    ensures
        !act_ok(h, cfg, l, a, Act::Gone),
{
}

/// Every finding above, for `critic::lemma_open_findings`.
pub proof fn lemma_account_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: (int, int, int), n: (u64, u64, u64),
    s: Seq<Fr>, p: SpecOutPacket, r: (Seq<u8>, Seq<u8>), y: SpecAck)
{
    if !must_close(h, cfg, l, a) && closed_by_us(h, a) is None {
        lemma_hang_up(h, cfg, l, a);
    }
    if deaf(l, at.0) && act_ok(h, cfg, l, l.acts.take(0), l.acts[0]) && 0 <= at.0 < h.len() && (h[at.0] matches Ev::Clock { slept, .. }
        && slept is None) && gone_ok(h, cfg, l, l.acts.take(2)) {
        lemma_deaf_life(h, cfg, l, at.0);
    }
    if a.len() > 0 && !(a.last() is Gone) && n.0 % 2 == 0 && h3_read(a, n.0) == (0nat, false) {
        lemma_idle_act(h, cfg, l, a, n.0);
    }
    if at.2 >= 0 && !owes_stream(h, cfg, a, l, n.0, at.2 as nat) && carried(h, a, n.0, at.2 as nat) {
        lemma_probe_not_owed(h, cfg, l, a, p.kind, n.0, at.2 as nat);
    }
    if !l.out.contains_key(3) {
        lemma_settings_not_owed(h, cfg, a, l);
    }
    if must_close(h, cfg, l, a) && closed_by_us(h, a) is None && end_at(h, cfg, l, a) == Some(n.1 as int) {
        lemma_silent_violation(h, cfg, l, a, n.1 as int, n.1);
    }
    if forall|off: nat, k: PacketKind, g: nat| (#[trigger] unprotected(h, cfg, l, a, ev_data(h[at.0]), off, k, g, largest_opened(a, k))) is Err {
        lemma_error_ignored(h, cfg, l, a, at.0);
    }
    if 0 <= at.1 < at.0 && (h[at.1] matches Ev::Rand { bytes } && bytes.len() == crate::io::RAND_POOL) && 0 <= at.2 && at.2 + 8
        <= tls_rand(h, at.1).len() && p.scid == tls_rand(h, at.1).subrange(at.2, at.2 + 8) && p.frames.len() == 0 {
        lemma_secret_on_the_wire(h, at.1, at.0, at.2, p);
    }
    if frame_ok(h, cfg, l, a, s, p.kind, p.pn, SpecFrame::ConnectionClose { app: true, error_code: n.0, frame_type: n.1, reason: r.0 }) {
        lemma_any_reason(h, cfg, l, a, s, p.kind, p.pn, true, n.0, n.1, r.0, n.2, r.1);
    }
    if frame_ok(h, cfg, l, a, s, p.kind, p.pn, SpecFrame::Ack(y)) {
        lemma_any_ack_delay(h, cfg, l, a, s, p.kind, p.pn, y, n.2);
    }
    if act_ok(h, cfg, l, a, Act::Acked { k: p.kind, pn: p.pn, grow: false }) {
        lemma_window_grows_unused(h, cfg, l, a, p.kind, p.pn);
    }
    lemma_free_measurements(h);
    if a.len() > 0 && !(a.last() is Gone) && persistent_loss(h, cfg, l, a, ev_peer(h[at.0]), at.1, at.2) {
        crate::critic::acts::lemma_persist_again(h, cfg, l, a, ev_peer(h[at.0]), at.1, at.2);
    }
    if a.len() > 0 && !(a.last() is Gone) && (l.acts[at.1] matches Act::Opened { at: b, off, gen, seen, p: q } && seen <= a.len()
        && opened_ok(h, cfg, l, a.push(Act::Tick { at: at.0 }), b, off, gen, seen, q)) {
        let x = l.acts[at.1];
        crate::critic::acts::lemma_opened_early(h, cfg, l, a, at.0, x->Opened_at, x->Opened_off, x->Opened_gen, x->Opened_seen, x->Opened_p);
    }
    if fresh_ok(h, at.1, p) && at.1 <= at.0 {
        lemma_draw_reused(h, at.1, at.0, p);
    }
    if tp_ok(h, cfg, l, r.0) && rfc_transport_params(r.1, false) == Ok::<SpecTp, _>(
        SpecTp { stateless_reset_token: Some(r.0), ..rfc_transport_params(l.tp, false)->Ok_0 },
    ) {
        lemma_any_reset_token(h, cfg, l, r.0, r.1, Some(r.0));
    }
    if a.len() > 0 && end_at(h, cfg, l, a) is None && (idle_at(h, cfg, l, a) matches Some(t) ==> time_of(h, a) < t) {
        lemma_handshake_deadline_forbidden(h, cfg, l, a);
    }
}

} // verus!
