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
    hide(reason_ok);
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
pub proof fn lemma_deaf_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int)
    requires
        l.acts == seq![x, Act::Tick { at }, Act::Gone],
        x is Opened,
        act_ok(h, cfg, l, Seq::empty(), x),
        0 <= at < h.len(),
        h[at] matches Ev::Clock { slept, .. } && slept is None,
        gone_ok(h, cfg, l, seq![x, Act::Tick { at }]),
    ensures
        life_ok(h, cfg, l),
        forall|b: int| b != at ==> #[trigger] until_tick(l, b) is None,
{
    hide(act_ok);
    hide(until_tick);
    hide(asleep_ok);
    lemma_deaf_acts(h, cfg, l, x, at);
    lemma_deaf_ticks(l, x, at);
    let a = l.acts;
    assert(a.len() == 3 && a.last() == Act::Gone && a[0] == x && a[1] == (Act::Tick { at }));
    assert(forall|i: int| 0 <= i < 3 && #[trigger] a[i] is Tick ==> i == 1);
    assert forall|b: int| 0 <= b < h.len() implies ((#[trigger] h[b]) matches Ev::Clock { slept: Some(until), .. } ==> (
    until_tick(l, b) matches Some(q) ==> asleep_ok(h.take(b), cfg, l, q, until))) by {
        assert(b != at ==> until_tick(l, b) is None);
    }
}

proof fn lemma_deaf_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int)
    requires
        l.acts == seq![x, Act::Tick { at }, Act::Gone],
        x is Opened,
        act_ok(h, cfg, l, Seq::empty(), x),
        0 <= at < h.len(),
        h[at] is Clock,
        gone_ok(h, cfg, l, seq![x, Act::Tick { at }]),
    ensures
        forall|i: int| 0 <= i < l.acts.len() ==> act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]),
{
    hide(act_ok);
    hide(gone_ok);
    let a = l.acts;
    assert(a.take(0) =~= Seq::<Act>::empty());
    assert(a.take(1) =~= seq![x]);
    assert(a.take(2) =~= seq![x, Act::Tick { at }]);
    lemma_deaf_steps(h, cfg, l, x, at);
    assert forall|i: int| 0 <= i < a.len() implies act_ok(h, cfg, l, a.take(i), #[trigger] a[i]) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

proof fn lemma_deaf_steps(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int)
    requires
        x is Opened,
        0 <= at < h.len(),
        h[at] is Clock,
        gone_ok(h, cfg, l, seq![x, Act::Tick { at }]),
    ensures
        act_ok(h, cfg, l, seq![x], Act::Tick { at }),
        act_ok(h, cfg, l, seq![x, Act::Tick { at }], Act::Gone),
{
    hide(gone_ok);
}

proof fn lemma_deaf_ticks(l: Life, x: Act, at: int)
    requires
        l.acts == seq![x, Act::Tick { at }, Act::Gone],
        x is Opened,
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

/// MM-5: the control stream and its SETTINGS are never owed (RFC 9114 §6.2.1: "Each side MUST initiate a single control
/// stream at the beginning of the connection and send its SETTINGS frame as the first frame on this stream"): a server
/// that never opens it owes nothing on it.
pub proof fn lemma_settings_not_owed(h: Seq<Ev>, a: Seq<Act>, l: Life)
    requires
        !l.out.contains_key(3),
    ensures
        forall|o: nat| !#[trigger] owes_stream(h, a, l, 3, o),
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
    hide(quic::ack::ack_contains);
    hide(was_opened);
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
pub proof fn lemma_account_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, at: (int, int, int), n: (u64, u64, u64),
    s: Seq<Fr>, p: SpecOutPacket, r: (Seq<u8>, Seq<u8>), y: SpecAck)
{
    hide(must_close);
    hide(closed_by_us);
    hide(act_ok);
    hide(gone_ok);
    hide(h3_read);
    hide(end_at);
    hide(idle_at);
    hide(time_of);
    hide(frame_ok);
    hide(unprotected);
    hide(tls_rand);
    if !must_close(h, cfg, l, a) && closed_by_us(h, a) is None {
        lemma_hang_up(h, cfg, l, a);
    }
    if l.acts == seq![x, Act::Tick { at: at.0 }, Act::Gone] && x is Opened && act_ok(h, cfg, l, Seq::empty(), x) && 0 <= at.0 < h.len()
        && (h[at.0] matches Ev::Clock { slept, .. } && slept is None) && gone_ok(h, cfg, l, seq![x, Act::Tick { at: at.0 }]) {
        lemma_deaf_life(h, cfg, l, x, at.0);
    }
    if a.len() > 0 && !(a.last() is Gone) && n.0 % 2 == 0 && h3_read(a, n.0) == (0nat, false) {
        lemma_idle_act(h, cfg, l, a, n.0);
    }
    if !l.out.contains_key(3) {
        lemma_settings_not_owed(h, a, l);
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
    if a.len() > 0 && end_at(h, cfg, l, a) is None && (idle_at(h, cfg, l, a) matches Some(t) ==> time_of(h, a) < t) {
        lemma_handshake_deadline_forbidden(h, cfg, l, a);
    }
}

} // verus!
