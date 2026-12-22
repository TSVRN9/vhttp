//! The findings the master statement has closed (docs/areas, mastercheck): the bad history each one showed accepted is
//! rejected.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::ack_track::ack_delay_field;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-1: the server hangs up on a client that did nothing wrong, in an Initial packet before the handshake is complete.
pub proof fn lemma_hang_up_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|app: bool, c: u64| !#[trigger] broken(h, cfg, l, a, app, c),
        forall|app: bool, c: u64| !#[trigger] may_close(h, cfg, l, a, app, c),
        !closed_by_them(h, a),
    ensures
        !close_ok(h, cfg, l, a, PacketKind::OneRtt, true, h3::codes::H3_NO_ERROR),
        !close_ok(h, cfg, l, a, PacketKind::Initial, false, APPLICATION_ERROR),
{
}

/// MM-2: a life that is over left out the clock read `h[b]` it lived through.
pub proof fn lemma_deaf_life_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, b: int)
    requires
        l.acts.len() == 3,
        l.acts[0] is Opened,
        l.acts[1] == (Act::Tick { at }),
        l.acts[2] is Gone,
        born(l) < b < at,
        b < h.len(),
        h[b] is Clock,
    ensures
        !life_ok(h, cfg, l),
{
    assert(until_tick(l, b) is None);
    assert(last_tick(l.acts) == Some(at)) by {
        assert(l.acts.drop_last().last() == l.acts[1]);
        reveal_with_fuel(last_tick, 3);
    }
}

/// MM-3: reading nothing counts as something done.
pub proof fn lemma_idle_act_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    ensures
        !act_ok(h, cfg, l, a, Act::Read { id, n: h3_read(a, id).0, fin: false }),
{
}

/// MM-4: the probe timeout expired and the server sleeps without a probe.
pub proof fn lemma_no_probe_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, until: Option<u64>)
    requires
        a.len() > 0,
        a.last() == (Act::Pto { k }),
        !discarded(h, cfg, l, a, k),
        may_answer(h, cfg, l, a),
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(owes_probe(a, k));
}

/// MM-6: a violation is met by silence.
pub proof fn lemma_silent_violation_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        must_close(h, cfg, l, a),
        closed_by_us(h, a) is None,
        !closed_by_them(h, a),
        !spent(h, cfg, l, a),
        may_answer(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
}

/// MM-6: a packet that opens to a connection error is passed over.
pub proof fn lemma_error_ignored_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, c: u64)
    requires
        refused_ok(h, cfg, l, a, at, off, g, a.len(), c),
        !ending(h, cfg, l, b),
    ensures
        !errors_seen(h, cfg, l, a, b, at),
{
}

/// MM-7: a connection ID, a reset token or a challenge has a byte of what TLS makes its secrets from.
pub proof fn lemma_secret_on_the_wire_rejects(h: Seq<Ev>, at: int, u: Use, x: Seq<u8>, q: int, o: int)
    requires
        o + x.len() > 3 * quic::conn::RAND_LEN,
        o < 3 * quic::conn::RAND_LEN + tls::codes::TLS_RAND_LEN,
    ensures
        !drawn_at(h, at, u, x, q, o),
{
}

/// MM-7b: two connections were given the reset token of one draw.
pub proof fn lemma_token_twice_rejects(x: Life, y: Life, m: u64, n: u64)
    requires
        x.tokens.contains_key(m),
        y.tokens.contains_key(n),
        x.tokens[m] == y.tokens[n],
    ensures
        !rand_apart(x, y),
{
}

/// MM-12: the token in our transport parameters was never drawn.
pub proof fn lemma_any_reset_token_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Seq<u8>)
    requires
        token_given(h, l, 0, x),
        !was_drawn(h, h.len() as int, Use::Token, x),
    ensures
        !life_ok(h, cfg, l),
{
}

/// MM-8: a close tells something in its reason, or names a frame type.
pub proof fn lemma_any_reason_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, app: bool,
    error_code: u64, frame_type: u64, reason: Seq<u8>)
    requires
        frame_type != 0 || reason.len() > 0,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::ConnectionClose { app, error_code, frame_type, reason }),
{
}

/// MM-8: an ACK's delay is not the one that was.
pub proof fn lemma_any_ack_delay_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, x: SpecAck)
    requires
        x.delay != ack_delay_field(time_of(h, a), opened_time(h, a, k, x.largest), cfg.params@.ack_delay_exponent),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::Ack(x)),
{
}

/// MM-8: the window grows by a packet sent while it was not in use.
pub proof fn lemma_unused_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        !window_used(h, cfg, l, a, k, pn),
    ensures
        !act_ok(h, cfg, l, a, Act::Acked { k, pn, grow: true }),
{
}

/// MM-9: a stop the client asked for is not answered with a reset.
pub proof fn lemma_no_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        owes_reset(h, l, a, id),
        may_go(h, cfg, l, a),
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
}

/// MM-11, which was too strict: the server may drop a handshake not complete by its deadline.
pub proof fn lemma_early_drop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        !hs_complete(h, cfg, l, a),
        end_at(h, cfg, l, a) is None,
        !spent(h, cfg, l, a),
        idle_at(h, cfg, l, a) matches Some(t) ==> time_of(h, a) < t,
    ensures
        act_ok(h, cfg, l, a, Act::Gone) == (hs_deadline(time_of(h, a.take(1))) <= time_of(h, a)),
{
}

/// MM-13: persistent congestion is counted again for the same lost packets.
pub proof fn lemma_persist_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0,
        a.last() == (Act::Persist { to }),
    ensures
        !act_ok(h, cfg, l, a, Act::Persist { to }),
{
    assert(pkts(h, a) == pkts(h, a.drop_last())) by {
        assert(pkts(h, a) =~= pkts(h, a.drop_last()));
    }
    assert(a.take(a.len() - 1) =~= a.drop_last());
    assert forall|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) implies persisted(h, a, to, j) by {
        assert(a[a.len() - 1] == (Act::Persist { to }));
    }
}

} // verus!
