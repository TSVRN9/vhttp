//! Free helper fns and lemmas of the connection.

use super::*;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::lemma_by_refl, crate::api_spec::ld_run::lemma_by_quiet, crate::api_spec::ld_run::lemma_sent_refl, crate::api_spec::ld_run::lemma_sent_chain, crate::api_spec::ld_run::lemma_dry_refl, crate::api_spec::ld_run::lemma_dry_chain, crate::api_spec::ld_run::lemma_dry_sent, crate::api_spec::ld_run::lemma_quiet_refl, crate::api_spec::ld_run::lemma_quiet_chain, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// A discarded space's CRYPTO send context was retired at its discard: terminal, its sets moved to its slot. A live one
/// was never reset and has no FIN (CRYPTO has neither, RFC 9000 §19.6), so it takes every write that fits.
/// Opaque: `wf` carries it as one atom; `lemma_ctx_done` states it.
#[verifier::opaque]
pub open spec fn ctx_done(c: SendStream, live: bool) -> bool {
    &&& !live ==> (c.state() is ResetRecvd || c.state() is DataRecvd) && c.ranges_held() == 0
    &&& live ==> c.reset_spec() is None && !c.fin_written_spec()
}

/// Both contexts' `ctx_done`, unfolded.
pub(super) proof fn lemma_ctx_both(c: Connection)
    ensures
        ctxs_done(c.ctx_i, c.live_i, c.ctx_h, c.live_h, c.tls_left@) == (ctx_done(c.ctx_i, c.live_i) && ctx_done(c.ctx_h, c.live_h)
            && c.ctx_i.cap_spec() == crate::send_stream::CRYPTO_SEND_CAP
            && c.ctx_h.cap_spec() == crate::send_stream::CRYPTO_SEND_CAP
            && c.ctx_i.all_written().len() + c.ctx_h.all_written().len() + c.tls_left@
                <= crate::send_stream::CRYPTO_SEND_CAP
            && (c.live_i ==> ctx_free(c.ctx_i)) && (c.live_h ==> ctx_free(c.ctx_h))),
        ctx_done(c.ctx_i, c.live_i) == ((!c.live_i ==> (c.ctx_i.state() is ResetRecvd || c.ctx_i.state() is DataRecvd)
            && c.ctx_i.ranges_held() == 0) && (c.live_i ==> c.ctx_i.reset_spec() is None && !c.ctx_i.fin_written_spec())),
        ctx_done(c.ctx_h, c.live_h) == ((!c.live_h ==> (c.ctx_h.state() is ResetRecvd || c.ctx_h.state() is DataRecvd)
            && c.ctx_h.ranges_held() == 0) && (c.live_h ==> c.ctx_h.reset_spec() is None && !c.ctx_h.fin_written_spec())),
{
    reveal(ctx_done);
    reveal(ctxs_done);
}

/// Both contexts' `ctx_done`, both queues' capacity at `CRYPTO_SEND_CAP` (every `SendStream` op keeps `cap_spec`), and
/// the bytes ever written to both, with the `left` TLS may still write, within one queue's
/// capacity; one atom in `wf`.
#[verifier::opaque]
pub open spec fn ctxs_done(ci: SendStream, li: bool, ch: SendStream, lh: bool, left: nat) -> bool {
    &&& ctx_done(ci, li) && ctx_done(ch, lh)
    &&& ci.cap_spec() == crate::send_stream::CRYPTO_SEND_CAP && ch.cap_spec() == crate::send_stream::CRYPTO_SEND_CAP
    &&& ci.all_written().len() + ch.all_written().len() + left <= crate::send_stream::CRYPTO_SEND_CAP
    &&& (li ==> ctx_free(ci)) && (lh ==> ctx_free(ch))
}

/// `crypto_due` of a level's send context.
pub open spec fn ctx_due(c: SendStream) -> bool {
    ||| c.data_owed_spec()
    ||| c.dat_due_spec()
    ||| c.next_off_spec() is Some && c.flight_spec() == Set::<(u64, u64)>::empty()
}

/// A CRYPTO send context holds nothing back: all it was given is flushed, and it has no flow control (RFC 9000 §7.5, §19.6).
pub open spec fn ctx_free(c: SendStream) -> bool {
    c.flush_point() == c.all_written().len() && c.max_spec() == VARINT_MAX
}

pub proof fn lemma_ctx_done(c: SendStream, live: bool)
    ensures
        ctx_done(c, live) == ((!live ==> (c.state() is ResetRecvd || c.state() is DataRecvd) && c.ranges_held() == 0) && (live
            ==> c.reset_spec() is None && !c.fin_written_spec())),
{
    reveal(ctx_done);
}

/// No level holds an unread in-order CRYPTO byte.
pub open spec fn crypto_all_drained(c: Connection) -> bool {
    forall|k: PacketKind| #[trigger] crypto_drained(c, k)
}

/// Level `k` holds no unread in-order CRYPTO byte: it has been read to its contiguous end.
pub open spec fn crypto_drained(c: Connection, k: PacketKind) -> bool {
    c.crypto_base_spec(k) == c.crypto_contiguous_spec(k)
}

/// The `n` bytes `crypto_read(k, ..)` hands over: level `k`'s received bytes (RFC 9000 §19.6: the CRYPTO frames' data
/// at their offsets) from its read offset on (QS-G, QSG-G2).
pub open spec fn crypto_read_bytes(c: Connection, k: PacketKind, n: nat) -> Seq<u8> {
    crate::reassembly::rfc_prefix(
        crate::reassembly::rfc_received(c.crypto_frames(k)),
        c.crx_spec(k).base_spec() + n,
    ).subrange(c.crx_spec(k).base_spec() as int, (c.crx_spec(k).base_spec() + n) as int)
}

/// How many bytes `crypto_read(k, max)` takes on an open connection: `max`, or every unread in-order byte if fewer.
pub open spec fn crypto_read_len(c: Connection, k: PacketKind, max: u64) -> nat {
    if max as int <= c.crypto_contiguous_spec(k) - c.crypto_base_spec(k) {
        max as nat
    } else {
        (c.crypto_contiguous_spec(k) - c.crypto_base_spec(k)) as nat
    }
}

/// The CRYPTO memory bound across calls: at every level, the positions held (unread in-order and out-of-order
/// bytes) are at most `MAX_CRYPTO_BUFFER`, and the read offset is at most the contiguous end.
pub open spec fn crypto_held_ok(c: Connection) -> bool {
    forall|k: PacketKind|
        #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER && c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k)
            // Each level's positions held plus its teardown slot's nodes: one store retired from at most a
            // datagram past `MAX_CRYPTO_BUFFER` (D6's slot bound).
            && c.crypto_load(k) <= MAX_CRYPTO_BUFFER + crate::aead::MAX_UDP_PAYLOAD
}

/// Level `k` still takes CRYPTO frames: the connection is open and (for Initial, Handshake) the level live.
pub open spec fn crypto_open_level(c: Connection, k: PacketKind) -> bool {
    c.phase_spec() is Open && (k is OneRtt || c.live(k))
}

/// Every level drained in `o` is drained in `c`.
pub open spec fn drained_kept(c: Connection, o: Connection) -> bool {
    forall|k: PacketKind| #[trigger] crypto_drained(o, k) ==> crypto_drained(c, k)
}

/// §8.1: trace `t1` starts with `t0` and then the receipt of an `n`-byte datagram. Opaque, so a
/// caller forwards it without unfolding sequence equality.
#[verifier::opaque]
pub open spec fn recv_counted(t0: Seq<AmpEv>, t1: Seq<AmpEv>, n: nat) -> bool {
    t1.len() > t0.len() && t1.take(t0.len() + 1 as int) == t0.push(AmpEv::Recv(n))
}

/// `a`, if any, is later than `now`.
pub open spec fn later(a: Option<u64>, now: u64) -> bool {
    a matches Some(d) ==> now < d
}

/// `r` is no later than `a`.
pub open spec fn covers(r: Option<u64>, a: Option<u64>) -> bool {
    a matches Some(d) ==> r matches Some(m) && m <= d
}

pub(super) proof fn lemma_covers_chain(a: Option<u64>, b: Option<u64>, c: Option<u64>)
    requires
        covers(a, b),
        covers(b, c),
    ensures
        covers(a, c),
{
}

/// The earlier deadline; None only when both are.
pub(super) fn earlier(a: Option<u64>, b: Option<u64>) -> (r: Option<u64>)
    ensures
        covers(r, a),
        covers(r, b),
        r == a || r == b,
{
    match (a, b) {
        (Some(x), Some(y)) => Some(if x <= y {
            x
        } else {
            y
        }),
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

/// Whether two optional byte strings are equal.
pub(super) fn opt_eq(a: Option<&[u8]>, b: Option<&[u8]>) -> (r: bool)
    ensures
        r == (opt_slice_view(a) == opt_slice_view(b)),
{
    match (a, b) {
        (Some(x), Some(y)) => eq_bytes(x, y),
        (None, None) => true,
        _ => false,
    }
}

/// A stream's receiving part fails only with constant codes.
pub(super) proof fn lemma_recv_err(id: u64, window: u64, t: Seq<SpecRecvIn>)
    ensures
        rfc_recv(id, window, t).err matches Some(c) ==> c <= VARINT_MAX,
    decreases t.len(),
{
    if t.len() > 0 {
        let p = t.drop_last();
        lemma_recv_err(id, window, p);
        assert(p.push(t.last()) =~= t);
        lemma_recv_push(id, window, p, t.last());
        // A delivery has no error path (D12): it keeps the error field.
        if let SpecRecvIn::Deliver { max } = t.last() {
            lemma_deliver_fields(id, rfc_recv(id, window, p), max);
        }
    }
}

/// `Streams::on_frame`'s error codes are in range.
pub(super) proof fn lemma_frame_err(s0: Streams, f: SpecFrame, r: Result<(), u64>)
    requires
        r == match rfc_stream_frame_check(s0.ids_spec(), f) {
            Some(c) => Err(c),
            None => rx_outcome(s0, f),
        },
    ensures
        r matches Err(c) ==> c <= VARINT_MAX,
{
    if let (Some(id), Some(i)) = (frame_stream_id(f), frame_recv_in(f)) {
        lemma_recv_err(id, s0.rx_window(id), s0.rx_trace(id).push(i));
    }
}

/// Nothing is logged on a path absent from the log.
pub(super) proof fn lemma_log_sends_absent(log: Seq<SpecOutDatagram>, q: PathId)
    requires
        forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).path != q,
    ensures
        log_sends(log, q) == Seq::<nat>::empty(),
    decreases log.len(),
{
    if log.len() > 0 {
        assert(log[log.len() - 1].path != q);
        assert forall|i: int| 0 <= i < log.drop_last().len() implies (#[trigger] log.drop_last()[i]).path != q by {
            assert(log.drop_last()[i] == log[i]);
        }
        lemma_log_sends_absent(log.drop_last(), q);
    }
}

/// The PATH_CHALLENGE frames of `s`.
pub(super) open(super) spec fn count_ch(s: Seq<Frame>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_ch(s.drop_last()) + if s.last() is PathChallenge {
            1nat
        } else {
            0
        }
    }
}

/// The PATH_CHALLENGE frames in `frames`.
#[verifier::spinoff_prover]
pub(super) fn count_challenges(frames: &[Frame]) -> (r: usize)
    ensures
        r == count_ch(frames@),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < frames.len()
        invariant
            n <= i <= frames@.len(),
            n == count_ch(frames@.take(i as int)),
        decreases frames@.len() - i,
    {
        proof {
            assert(frames@.take(i + 1).drop_last() =~= frames@.take(i as int));
        }
        if matches!(frames[i], Frame::PathChallenge(_)) {
            n += 1;
        }
        i += 1;
    }
    proof {
        assert(frames@.take(i as int) =~= frames@);
    }
    n
}

/// One pass over a packet's frames, one unit a frame: whether the packet is ack-eliciting (`is_ack_eliciting`),
/// whether some frame is not a probing frame (§9.1), and its PATH_CHALLENGE frames (`count_challenges`).
#[verifier::spinoff_prover]
pub(super) fn scan_frames_b(frames: &[Frame], Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, bool, usize))
    requires
        old(bud).n() >= frames@.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() == frames@.len(),
        r.0 == exists|i: int| 0 <= i < frames.len() && ack_eliciting(spec_frame_type(#[trigger] frames@[i]@)),
        r.1 == exists|i: int|
            #![trigger frames@[i]]
            0 <= i < frames@.len() && !(frames@[i] is PathChallenge || frames@[i] is PathResponse
                || frames@[i] is NewConnectionId || frames@[i] is Padding),
        r.2 == count_ch(frames@),
{
    let mut eliciting = false;
    let mut non_probing = false;
    let mut n: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(frames@.take(0) =~= Seq::<Frame>::empty());
    }
    while i < frames.len()
        invariant
            bud.asked() <= old(bud).asked(),
            old(bud).n() >= frames@.len(),
            old(bud).n() - bud.n() == i,
            n <= i <= frames@.len(),
            n == count_ch(frames@.take(i as int)),
            eliciting == exists|j: int| 0 <= j < i && ack_eliciting(spec_frame_type(#[trigger] frames@[j]@)),
            non_probing == exists|j: int|
                #![trigger frames@[j]]
                0 <= j < i && !(frames@[j] is PathChallenge || frames@[j] is PathResponse
                    || frames@[j] is NewConnectionId || frames@[j] is Padding),
        decreases frames@.len() - i,
    {
        tick(Tracked(bud), 1);
        proof {
            assert(frames@.take(i + 1).drop_last() =~= frames@.take(i as int));
        }
        if matches!(frames[i], Frame::PathChallenge(_)) {
            n += 1;
        }
        let ty = frame_type_of(&frames[i]);
        let e = !(ty == FRAME_PADDING || ty == FRAME_ACK || ty == FRAME_ACK_ECN || ty == FRAME_CONNECTION_CLOSE
            || ty == FRAME_CONNECTION_CLOSE_APP);
        let p = matches!(
            frames[i],
            Frame::PathChallenge(_) | Frame::PathResponse(_) | Frame::NewConnectionId { .. } | Frame::Padding
        );
        assert(e == ack_eliciting(spec_frame_type(frames@[i as int]@)));
        eliciting = eliciting || e;
        non_probing = non_probing || !p;
        i += 1;
    }
    proof {
        assert(frames@.take(i as int) =~= frames@);
    }
    (eliciting, non_probing, n)
}

/// `scan_frames_b`'s first answer, over the frames' views.
pub(super) proof fn lemma_elicit_view(fs: Seq<Frame>)
    ensures
        crate::payload::frames_elicit(frames_view(fs)) == exists|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]@)),
{
    let v = frames_view(fs);
    if crate::payload::frames_elicit(v) {
        let i = choose|i: int| 0 <= i < v.len() && ack_eliciting(spec_frame_type(#[trigger] v[i]));
        assert(v[i] == fs[i]@);
    }
    if exists|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]@)) {
        let i = choose|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]@));
        assert(v[i] == fs[i]@);
    }
}

/// `scan_frames_b`'s second answer, over the frames' views.
pub(super) proof fn lemma_probe_view(fs: Seq<Frame>)
    ensures
        crate::api_spec::conn_paths::frames_probe(frames_view(fs)) == !exists|i: int|
            #![trigger fs[i]]
            0 <= i < fs.len() && !(fs[i] is PathChallenge || fs[i] is PathResponse || fs[i] is NewConnectionId || fs[i] is Padding),
{
    let v = frames_view(fs);
    assert forall|i: int| 0 <= i < fs.len() implies ((#[trigger] fs[i] is PathChallenge || fs[i] is PathResponse || fs[i] is NewConnectionId
        || fs[i] is Padding) == (v[i] is PathChallenge || v[i] is PathResponse || v[i] is NewConnectionId || v[i] is Padding)) by {
        assert(v[i] == fs[i]@);
    }
    if crate::api_spec::conn_paths::frames_probe(v) {
        assert forall|i: int| #![trigger fs[i]] 0 <= i < fs.len() implies fs[i] is PathChallenge || fs[i] is PathResponse || fs[i] is NewConnectionId
            || fs[i] is Padding by {
            assert(v[i] == fs[i]@);
        }
    } else {
        let i = choose|i: int| 0 <= i < v.len() && !((#[trigger] v[i]) is PathChallenge || v[i] is PathResponse || v[i] is NewConnectionId || v[i] is Padding);
        assert(v[i] == fs[i]@);
    }
}

/// `TransportParams` derives no `Clone`.
pub(crate) fn copy_tp(t: &TransportParams) -> (r: TransportParams)
    ensures
        r@ == t@,
{
    TransportParams {
        original_destination_connection_id: copy_opt(&t.original_destination_connection_id),
        max_idle_timeout: t.max_idle_timeout,
        stateless_reset_token: t.stateless_reset_token,
        max_udp_payload_size: t.max_udp_payload_size,
        initial_max_data: t.initial_max_data,
        initial_max_stream_data_bidi_local: t.initial_max_stream_data_bidi_local,
        initial_max_stream_data_bidi_remote: t.initial_max_stream_data_bidi_remote,
        initial_max_stream_data_uni: t.initial_max_stream_data_uni,
        initial_max_streams_bidi: t.initial_max_streams_bidi,
        initial_max_streams_uni: t.initial_max_streams_uni,
        ack_delay_exponent: t.ack_delay_exponent,
        max_ack_delay: t.max_ack_delay,
        disable_active_migration: t.disable_active_migration,
        active_connection_id_limit: t.active_connection_id_limit,
        initial_source_connection_id: copy_opt(&t.initial_source_connection_id),
        retry_source_connection_id: copy_opt(&t.retry_source_connection_id),
    }
}

pub(super) fn copy_opt(o: &Option<Vec<u8>>) -> (r: Option<Vec<u8>>)
    ensures
        opt_view(r) == opt_view(*o),
{
    match o {
        Some(v) => Some(exact_copy(v.as_slice())),
        None => None,
    }
}

#[verifier::spinoff_prover]
pub(super) fn has_token(v: &CapVec<[u8; 16]>, t: &[u8; 16]) -> (r: bool)
    requires
        v.wf(),
    ensures
        r == v@.contains(*t),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            v.wf(),
            i <= v@.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != *t,
        decreases v@.len() - i,
    {
        let x = *v.index(i);
        if eq_bytes(x.as_slice(), t.as_slice()) {
            proof {
                assert(x =~= *t);
                assert(v@[i as int] == *t);
            }
            return true;
        }
        i += 1;
    }
    false
}

/// A `RemoveToken` for every token of `reg` that `used` lacks, and for no other.
#[verifier::spinoff_prover]
pub(super) fn push_removes(reg: &CapVec<[u8; 16]>, used: &CapVec<[u8; 16]>, out: &mut Vec<CidUpdate>)
    requires
        reg.wf(),
        used.wf(),
    ensures
        final(out)@.len() <= old(out)@.len() + reg@.len(),
        final(out)@.len() >= old(out)@.len(),
        forall|i: int| 0 <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
        forall|i: int|
            old(out)@.len() <= i < final(out)@.len() ==> (
            #[trigger] final(out)@[i] matches CidUpdate::RemoveToken(t) && reg@.contains(t)
                && !used@.contains(t)),
        forall|i: int|
            0 <= i < reg@.len() && !used@.contains(reg@[i]) ==> exists|w: int|
                old(out)@.len() <= w < final(out)@.len() && #[trigger] final(out)@[w]
                    == CidUpdate::RemoveToken(#[trigger] reg@[i]),
{
    let ghost s0 = out@;
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            reg.wf(),
            used.wf(),
            out@.len() <= s0.len() + i,
            i <= reg@.len(),
            out@.len() >= s0.len(),
            forall|k: int| 0 <= k < s0.len() ==> #[trigger] out@[k] == s0[k],
            forall|k: int|
                s0.len() <= k < out@.len() ==> (#[trigger] out@[k] matches CidUpdate::RemoveToken(t)
                    && reg@.contains(t) && !used@.contains(t)),
            forall|k: int|
                0 <= k < i && !used@.contains(reg@[k]) ==> exists|w: int|
                    s0.len() <= w < out@.len() && #[trigger] out@[w] == CidUpdate::RemoveToken(
                        #[trigger] reg@[k],
                    ),
        decreases reg@.len() - i,
    {
        let t = *reg.index(i);
        proof {
            assert(reg@[i as int] == t);
        }
        if !has_token(used, &t) {
            let ghost o = out@;
            out.push(CidUpdate::RemoveToken(t));
            proof {
                assert(out@[o.len() as int] == CidUpdate::RemoveToken(t));
                assert forall|k: int| s0.len() <= k < out@.len() implies (
                #[trigger] out@[k] matches CidUpdate::RemoveToken(x) && reg@.contains(x)
                    && !used@.contains(x)) by {
                    if k < o.len() {
                        assert(out@[k] == o[k]);
                    }
                }
                assert forall|k: int|
                    0 <= k < i + 1 && !used@.contains(reg@[k]) implies exists|w: int|
                    s0.len() <= w < out@.len() && #[trigger] out@[w] == CidUpdate::RemoveToken(
                        #[trigger] reg@[k],
                    ) by {
                    if k < i {
                        let w = choose|w: int|
                            s0.len() <= w < o.len() && #[trigger] o[w] == CidUpdate::RemoveToken(
                                reg@[k],
                            );
                        assert(out@[w] == o[w]);
                    } else {
                        assert(out@[o.len() as int] == CidUpdate::RemoveToken(reg@[k]));
                    }
                }
            }
        }
        i += 1;
    }
}

/// An `AddToken` for every token of `used` that `reg` lacks, and for no other.
#[verifier::spinoff_prover]
pub(super) fn push_adds(reg: &CapVec<[u8; 16]>, used: &CapVec<[u8; 16]>, out: &mut Vec<CidUpdate>)
    requires
        reg.wf(),
        used.wf(),
    ensures
        final(out)@.len() <= old(out)@.len() + used@.len(),
        final(out)@.len() >= old(out)@.len(),
        forall|i: int| 0 <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
        forall|i: int|
            old(out)@.len() <= i < final(out)@.len() ==> (
            #[trigger] final(out)@[i] matches CidUpdate::AddToken(t) && used@.contains(t)
                && !reg@.contains(t)),
        forall|i: int|
            0 <= i < used@.len() && !reg@.contains(used@[i]) ==> exists|w: int|
                old(out)@.len() <= w < final(out)@.len() && #[trigger] final(out)@[w]
                    == CidUpdate::AddToken(#[trigger] used@[i]),
{
    let ghost s0 = out@;
    let mut i: usize = 0;
    while i < used.len()
        invariant
            reg.wf(),
            used.wf(),
            out@.len() <= s0.len() + i,
            i <= used@.len(),
            out@.len() >= s0.len(),
            forall|k: int| 0 <= k < s0.len() ==> #[trigger] out@[k] == s0[k],
            forall|k: int|
                s0.len() <= k < out@.len() ==> (#[trigger] out@[k] matches CidUpdate::AddToken(t)
                    && used@.contains(t) && !reg@.contains(t)),
            forall|k: int|
                0 <= k < i && !reg@.contains(used@[k]) ==> exists|w: int|
                    s0.len() <= w < out@.len() && #[trigger] out@[w] == CidUpdate::AddToken(
                        #[trigger] used@[k],
                    ),
        decreases used@.len() - i,
    {
        let t = *used.index(i);
        proof {
            assert(used@[i as int] == t);
        }
        if !has_token(reg, &t) {
            let ghost o = out@;
            out.push(CidUpdate::AddToken(t));
            proof {
                assert(out@[o.len() as int] == CidUpdate::AddToken(t));
                assert forall|k: int| s0.len() <= k < out@.len() implies (
                #[trigger] out@[k] matches CidUpdate::AddToken(x) && used@.contains(x)
                    && !reg@.contains(x)) by {
                    if k < o.len() {
                        assert(out@[k] == o[k]);
                    }
                }
                assert forall|k: int|
                    0 <= k < i + 1 && !reg@.contains(used@[k]) implies exists|w: int|
                    s0.len() <= w < out@.len() && #[trigger] out@[w] == CidUpdate::AddToken(
                        #[trigger] used@[k],
                    ) by {
                    if k < i {
                        let w = choose|w: int|
                            s0.len() <= w < o.len() && #[trigger] o[w] == CidUpdate::AddToken(
                                used@[k],
                            );
                        assert(out@[w] == o[w]);
                    } else {
                        assert(out@[o.len() as int] == CidUpdate::AddToken(used@[k]));
                    }
                }
            }
        }
        i += 1;
    }
}

// ---- The ACK twins' budget arithmetic (FD-7 lane conn).

/// The frames the records `s` hold, summed: an ACK's sending-part worker calls are at most these (L-QC-1).
pub open spec fn rec_frames(s: Seq<SentPacket>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        rec_frames(s.drop_last()) + s.last().frames@.len()
    }
}

/// Before a call in an ACK loop: what is left covers its `f` worker calls and its removal room.
pub proof fn lemma_ack_room(b0: nat, u0: nat, n_old: nat, n0: nat, cg: nat, cp: nat, tot: nat, p: nat, f: nat)
    requires
        b0 >= (n_old + 1) * cg + cp * tot,
        b0 - u0 <= (n_old - n0) * cg + cp * p,
        p + f <= tot,
        n0 <= n_old,
    ensures
        u0 >= (n0 + 1) * cg + cp * f,
        u0 >= cp * f + cg,
{
    assert(u0 >= (n0 + 1) * cg + cp * f) by (nonlinear_arith)
        requires
            b0 >= (n_old + 1) * cg + cp * tot,
            b0 - u0 <= (n_old - n0) * cg + cp * p,
            p + f <= tot,
            n0 <= n_old,
    ;
    assert((n0 + 1) * cg >= cg) by (nonlinear_arith);
}

/// After a call in an ACK loop: the spent budget adds up.
pub proof fn lemma_ack_step(b0: nat, u0: nat, u1: nat, n_old: nat, n0: nat, n1: nat, cg: nat, cp: nat, p: nat, f: nat)
    requires
        b0 - u0 <= (n_old - n0) * cg + cp * p,
        u0 - u1 <= cp * f + (n0 - n1) * cg,
        n1 <= n0 <= n_old,
    ensures
        b0 - u1 <= (n_old - n1) * cg + cp * (p + f),
{
    assert(b0 - u1 <= (n_old - n1) * cg + cp * (p + f)) by (nonlinear_arith)
        requires
            b0 - u0 <= (n_old - n0) * cg + cp * p,
            u0 - u1 <= cp * f + (n0 - n1) * cg,
            n1 <= n0 <= n_old,
    ;
}


pub proof fn lemma_pdrop_take(ps: Seq<SpecPlain>, i: int)
    requires
        0 <= i < ps.len(),
    ensures
        c_pdrop(ps.take(i + 1)) == c_pdrop(ps.take(i)) + 4 + 2 * ps[i].frames.len(),
{
    assert(ps.take(i + 1).drop_last() =~= ps.take(i));
}

pub proof fn lemma_pdrop_le(ps: Seq<SpecPlain>, i: int)
    requires
        0 <= i <= ps.len(),
    ensures
        c_pdrop(ps.take(i)) <= c_pdrop(ps),
    decreases ps.len() - i,
{
    if i == ps.len() {
        assert(ps.take(i) =~= ps);
    } else {
        lemma_pdrop_take(ps, i);
        lemma_pdrop_le(ps, i + 1);
    }
}

/// Ticks what `on_datagram` frees of the packets it is handed (`c_pdrop`, fix round 2: four per packet, two per frame).
pub fn tick_pdrop(packets: &Vec<PlainPacket>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= c_pdrop(crate::protect::plains_view(packets@)),
    ensures
        final(bud).asked() <= old(bud).asked(),
        old(bud).n() - final(bud).n() == c_pdrop(crate::protect::plains_view(packets@)),
{
    let ghost pv = crate::protect::plains_view(packets@);
    let ghost b0 = bud.n();
    let mut i: usize = 0;
    proof {
        assert(pv.take(0) =~= Seq::<SpecPlain>::empty());
    }
    while i < packets.len()
        invariant
            bud.asked() <= old(bud).asked(),
            i <= packets@.len(),
            pv == crate::protect::plains_view(packets@),
            b0 == old(bud).n(),
            b0 >= c_pdrop(pv),
            b0 - bud.n() == c_pdrop(pv.take(i as int)),
        decreases packets@.len() - i,
    {
        proof {
            lemma_pdrop_take(pv, i as int);
            lemma_pdrop_le(pv, i as int + 1);
            assert(pv[i as int].frames.len() == packets@[i as int].frames@.len());
        }
        tick(Tracked(bud), 4);
        let n = packets[i].frames.len() as u64;
        if n > 0 {
            tick(Tracked(bud), n);
            tick(Tracked(bud), n);
        }
        i += 1;
    }
    proof {
        assert(pv.take(packets@.len() as int) =~= pv);
    }
}

// ---- The transmit twins' budget (FD-7 lane conn).

/// One CRYPTO chunk's poll: `next_off_b` and `poll_data_b` at height at most 126, its copy within a datagram.
pub open spec fn c_tx_crypto() -> nat {
    c_poll_it() + MAX_DATAGRAM as nat
}

/// One 1-RTT packet's stream poll: `Streams::poll_frames_b` within a datagram (input-only: no entry count).
pub open spec fn c_tx_stream() -> nat {
    c_poll(MAX_DATAGRAM as nat)
}

/// One level's budgeted discard (`discard_b`): the CRYPTO store's retire (a join onto the slot, heights at most 126),
/// the send context's (`c_sfree()`) and the recovery's (`RecSpaces::discard_b`, RFC 9002 §6.4; QC-6a2).
pub open spec fn c_disc_one() -> nat {
    crate::avl::c_join2() * 127 + 1 + c_sfree() + crate::api::cost::x_rec(0)
}

/// N8 (`retire_one_rtt`): a Closed connection's 1-RTT receive ranges and undelivered stream events dropped: a free
/// per `Data` event's payload (at most `EV_CAP`) and one for the ranges' buffer.
pub open spec fn c_one_rtt_retire() -> nat {
    crate::streams::EV_CAP as nat + 1
}

/// A discard's budget as its callers state it: one level's (`c_disc_one`) and the Closed retire's 1-RTT part
/// (`c_one_rtt_retire`), which `discard_closed_b` pays from its two levels' budgets (N8; ruling N8-R3).
pub open spec fn c_disc() -> nat {
    c_disc_one() + c_one_rtt_retire()
}

/// One packet of space `k`'s frames: its CID frames and its stream poll (1-RTT) or its CRYPTO chunk.
pub open spec fn c_tx_fr(k: PacketKind) -> nat {
    if k is OneRtt {
        c_tx_new_cid() + c_tx_retire_cid() + c_tx_stream()
    } else {
        c_tx_crypto()
    }
}

/// QC6-CUT5: collecting a packet of space `k`: its frames and the send-room query on `rs` (RFC 9002 §7).
pub open spec fn c_tx_col(k: PacketKind) -> nat {
    c_tx_fr(k) + crate::api::cost::x_rec(0)
}

/// QC6-CUT5: an ack-eliciting packet's record on `rs` (RFC 9002 A.5 `OnPacketSent`): its descriptors (D19) and the
/// store's insert.
pub open spec fn c_tx_com() -> nat {
    crate::rec_frames::c_rec_frames(crate::sent::MAX_REC_FRAMES as nat) + crate::sent_store::c_st_sent()
        + crate::api::cost::x_rec(0)
}

/// One packet of space `k`: collected, and recorded once its datagram is padded.
pub open spec fn c_tx_pkt(k: PacketKind) -> nat {
    c_tx_col(k) + c_tx_com()
}

/// One datagram's packets: an Initial, a Handshake and a 1-RTT packet at most.
pub open spec fn c_tx_pkts() -> nat {
    c_tx_pkt(PacketKind::Initial) + c_tx_pkt(PacketKind::Handshake) + c_tx_pkt(PacketKind::OneRtt)
}

/// The windows of the paths owed a PATH frame, each read once (`choose_path`).
pub open spec fn c_paths() -> nat {
    MAX_PATHS as nat * crate::api::cost::x_rec(0)
}

/// One datagram: a path datagram, or one of data once no path datagram fits.
pub open spec fn c_tx_one() -> nat {
    c_paths() + c_tx_pkts()
}

/// One datagram's packets collected; their records (`c_tx_com` each) follow in one pass.
pub open spec fn c_tx_cols() -> nat {
    c_tx_col(PacketKind::Initial) + c_tx_col(PacketKind::Handshake) + c_tx_col(PacketKind::OneRtt)
}

/// QC6CUT5-R4: `poll_transmit`'s eviction round: a store's oldest record evicted as lost (`RecSpaces::evict_b`) and
/// its loss time cleared (`loss_time_b`).
pub open spec fn c_evict() -> nat {
    crate::sent_store::c_st_pop() + crate::api::cost::x_rec(0) + crate::sent_store::c_st_first()
        + crate::api::cost::x_rec(0)
}

/// One free round: an eviction when the pump has no work, then a pump step.
pub open spec fn c_free_one() -> nat {
    c_evict() + c_pump_rec()
}

/// `poll_transmit`'s free rounds: three at most.
pub open spec fn c_free() -> nat {
    3 * c_free_one()
}

/// One datagram (`poll_transmit`): the free rounds (QC6CUT5-R4), then its packets, or the mark that nothing is left.
pub open spec fn c_tx() -> nat {
    c_free() + c_tx_one() + 2 * crate::api::cost::x_rec(0)
}

/// The record's part as a number.
pub proof fn lemma_tx_com()
    ensures
        c_tx_com() + crate::api::cost::x_rec(0) <= 0x1000,
{
    crate::api::cost::lemma_rec_cost_values();
    crate::sent_store::lemma_st_costs();
    assert(crate::rec_frames::c_rec_frames(crate::sent::MAX_REC_FRAMES as nat) == 2 * 16 + 16 + 3);
}

/// A send context's per-call height terms within the transmit constants (heights at most 126).
pub proof fn lemma_ctx_room(p: SendStream)
    requires
        p.wf(),
    ensures
        crate::ranges::c_rs() * (p.ht() + 1) <= crate::ranges::c_rs() * 127,
        c_ss1() * (p.ht() + 1) + c_ss2() * crate::ranges::MAX_FLUSH <= c_ack_part(),
{
    p.lemma_ht_le();
    assert(crate::ranges::c_rs() * (p.ht() + 1) <= crate::ranges::c_rs() * 127) by (nonlinear_arith)
        requires
            p.ht() <= 126,
    ;
    assert(c_ss1() * (p.ht() + 1) <= c_ss1() * 127) by (nonlinear_arith)
        requires
            p.ht() <= 126,
    ;
}

/// A stream poll within a datagram is within `c_tx_stream()`.
pub proof fn lemma_tx_stream_le(l: nat)
    requires
        l <= MAX_DATAGRAM,
    ensures
        c_tx_poll(l) <= c_tx_stream(),
{
    assert((c_poll_it() + 1) * l <= (c_poll_it() + 1) * MAX_DATAGRAM as nat) by (nonlinear_arith)
        requires
            l <= MAX_DATAGRAM,
    ;
}

/// `Streams::poll_frames_b`'s bound at room `l`.
pub open spec fn c_tx_poll(l: nat) -> nat {
    c_poll(l)
}

/// The transmit budget fits ConnApi's `poll_transmit` cost (`x_conn(MAX_DATAGRAM)`, api/cost.rs).
pub proof fn lemma_tx_fits()
    ensures
        c_tx() <= crate::api::cost::x_conn(MAX_DATAGRAM as nat),
{
    crate::api::cost::lemma_conn_cost_values();
    crate::api::cost::lemma_rec_cost_values();
    lemma_tx_com();
    assert(c_free() <= 0x40_0000) by (compute);
    assert(c_tx_new_cid() + c_tx_retire_cid() + c_tx_stream() + 2 * c_tx_crypto() + 5 * 0x1000 + 0x40_0000 <= 0x4_0000 * 1200 + 0x4_0000) by (compute);
}

} // verus!
