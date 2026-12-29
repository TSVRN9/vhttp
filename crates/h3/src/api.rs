//! `H3Api` (SC-1b, design §7.1, §9.6): an HTTP/3 connection's frozen contract, stated over its view `SpecH3`
//! (api_spec/h3_view.rs). Each method ensures its `h3_step_<name>` (api_spec/h3_step.rs, `H3Conn`'s ensures over the
//! view: `rfc_req`/`events_fs` through `req_call`/`uni_fed`, `step` and the stream-level frame) and P6's code bound
//! on every CloseConnection it emits, and a bound on every StreamWrite's length (`h3_writes_le`, ruling H34F-R6;
//! api_spec/h3_wlen.rs); its outputs come back by move, and `send_response`'s refusal carries the
//! acceptance clause `allowed_h3_response_err` (rule 5). `sat_H3Api` is the satisfiability witness.
//! Not stated here (fill H3-5, ruled in the T21 report): `retire_section(&mut self, r: ReqHeaders)`, whose argument
//! type does not exist before 9b5 Stage B.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::h3_must::h3_must_close;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::h3_refused::h3_refused;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::h3_heads::{h3_head_kept, h3_heads_ok};
use crate::api_spec::h3_step::*;
use crate::api_spec::h3_view::SpecH3;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
use crate::frame::*;
use crate::message::{Response, SpecResponse};
#[allow(unused_imports)]
use crate::request::SpecReqEvent;
use crate::uni::SeenUni;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use crate::limits::{H3_MAX_PEER_STREAMS, H3_MAX_PEER_UNI};
#[allow(unused_imports)]
use wire::varint::*;
// A spec fn: erased from a plain (non-Verus) build, so imported only where ghost code is kept.
#[cfg(verus_keep_ghost)]
use crate::message::valid_response_f;

verus! {

/// ⌊log2 n⌋ (0 for n <= 1): the cost vocabulary's tree-height term, O(log n) per call (rule 7). quic's and quictls's
/// traits use it too.
pub open spec fn cost_log2(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + cost_log2(n / 2)
    }
}

/// P6 (Phase 9 spec §3.3): every CloseConnection carries a code QUIC can encode, so the glue's `wire_code` is the
/// identity and the close triple names h3's own code.
pub open spec fn h3_close_codes_ok(o: Seq<SpecOutput>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::CloseConnection { code } ==> code
        <= VARINT_MAX)
}

/// Every `StreamWrite` in `o` carries at most `w` bytes (ruling H34F-R6: each output-emitting `H3Api` call states
/// such a bound, so a caller that queues the writes can bound its queue).
pub open spec fn h3_writes_le(o: Seq<SpecOutput>, w: int) -> bool {
    forall|i: int| 0 <= i < o.len() ==> (#[trigger] o[i] matches SpecOutput::StreamWrite { data, .. } ==> data.len()
        <= w)
}

/// `s` holds a request head (RFC 9114 §4.1: a request stream carries one, so a stream whose head arrived gets no
/// second).
pub open spec fn h3_has_head(s: Seq<SpecReqEvent>) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]) is Head
}

/// Ruling H34F-R16: h3 emits no StreamWrite on stream `y` from any later `on_stream_data`, `on_stream_reset`,
/// `on_stop_sending` or `start` while this holds of its view: the connection closed; `y` is our control stream with its
/// preamble written (one preamble over the connection's life, RFC 9114 §6.2.1); `y` is neither the control stream nor
/// a request stream; or `y` is a request stream h3 tracks that is no longer received (answered, finished or
/// abandoned) or whose head arrived (handed to the application, or answered: h3 answers only at a header
/// section, RFC 9114 §4.1's one request per stream).
pub open spec fn h3_quiet(v: SpecH3, y: u64) -> bool {
    ||| v.v_closed()
    ||| (y == 3 && v.v_ctrl_bytes().len() > 0)
    ||| (y != 3 && y % 4 != 0)
    ||| (y % 4 == 0 && v.v_req_known(y) && (!v.v_req_receiving(y) || h3_has_head(v.v_req_hist(y).1)))
}

/// Some StreamWrite of `o` is on stream `y`.
pub open spec fn h3_written(o: Seq<SpecOutput>, y: u64) -> bool {
    exists|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite && o[i]->StreamWrite_stream_id == y
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-4.2
//# Each endpoint MUST initiate, at most, one encoder stream and, at most, one decoder stream.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2.3
//# When the maximum table capacity is zero, the encoder MUST NOT insert
//# entries into the dynamic table and MUST NOT send any encoder
//# instructions on the encoder stream.
/// Every StreamWrite of `o` is on stream `id` (ruling H34F-R16: a peer-event call writes only the stream it was fed,
/// `start` only our control stream).
pub open spec fn h3_writes_only(o: Seq<SpecOutput>, id: u64) -> bool {
    forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite ==> o[i]->StreamWrite_stream_id == id
}

/// Ruling H3W-R18a: every ResetStream and StopSending of `o` is on stream `id` (a peer-event call resets or stops only
/// the stream it was fed), so a stream the glue holds no event of keeps its sending and receiving parts.
pub open spec fn h3_resets_only(o: Seq<SpecOutput>, id: u64) -> bool {
    forall|i: int|
        0 <= i < o.len() ==> (#[trigger] o[i] is ResetStream ==> o[i]->ResetStream_stream_id == id) && (o[i] is StopSending
            ==> o[i]->StopSending_stream_id == id)
}

/// Ruling H34F-R16, the StreamWrites of one peer-event call or `start` (the writes h3 emits on its own): each names a
/// stream that was not `h3_quiet`, there is at most one, and every stream quiet before or written now is quiet after
/// (or no longer tracked). So h3 writes a stream at most once while it tracks it, and never one whose request it
/// handed to the application.
pub open spec fn h3_writes_new(old: SpecH3, new: SpecH3, o: Seq<SpecOutput>) -> bool {
    &&& forall|i: int| 0 <= i < o.len() && (#[trigger] o[i]) is StreamWrite ==> !h3_quiet(old, o[i]->StreamWrite_stream_id)
    &&& forall|i: int, j: int|
        0 <= i < o.len() && 0 <= j < o.len() && (#[trigger] o[i]) is StreamWrite && (#[trigger] o[j]) is StreamWrite
            ==> i == j
    &&& forall|y: u64| (h3_quiet(old, y) || h3_written(o, y)) ==> #[trigger] h3_quiet(new, y) || !new.v_req_known(y)
}

/// Ruling H34F-R16: h3 stops tracking a request stream only when the call ended it both ways: the stream `id` the
/// call was for, with its FIN seen now (`fin`) or before (RFC 9114 §4.1: the request ended and our response is done
/// or abandoned). A closing call is not bound.
pub open spec fn h3_kept(old: SpecH3, new: SpecH3, id: u64, fin: bool) -> bool {
    forall|y: u64|
        old.v_req_known(y) && !(#[trigger] new.v_req_known(y)) && !new.v_closed() ==> y == id && (fin
            || old.v_req_state(y)->0.fin_seen)
}

/// Ruling H34F-R16: after `on_stream_data` on request stream `id`, h3 tracks it unless the call or an earlier one saw
/// its FIN (a stream fed without FIN stays tracked, even a new one h3 answered itself), or the call closed.
pub open spec fn h3_fed_kept(old: SpecH3, new: SpecH3, id: u64, fin: bool) -> bool {
    id % 4 == 0 && !new.v_req_known(id) && !new.v_closed() ==> fin || (old.v_req_known(id)
        && old.v_req_state(id)->0.fin_seen)
}

/// The most bytes `send_response`'s one write of `r` carries: the encoded field section (at most `fields_size + 2`,
/// `response_wire`), the body as its first piece, and the HEADERS and DATA frame headers (at most 16 bytes each). The
/// glue's `h3s_resp_over` is this expression over its piece cap.
pub open spec fn h3_resp_write_max(r: SpecResponse) -> int {
    fields_size(resp_fields(r)) + 2 + r.body.len() + 32
}

/// The most bytes `send_body`'s one write of a `d`-byte piece carries: the piece and its DATA frame header.
pub open spec fn h3_body_write_max(d: nat) -> int {
    d as int + 16
}

/// The most bytes a write on our control stream carries (`start`, `shutdown`): the stream type and SETTINGS frame
/// (`ctrl_preamble`, 10 bytes today), or one GOAWAY frame (at most 10). Set with headroom for more SETTINGS.
pub open spec fn h3_ctrl_write_max() -> int {
    64
}

/// The most bytes a response h3 answers itself carries (`on_stream_data`'s 501, 421 and 431): `h3_resp_write_max` of an
/// empty response, whose one `:status` line has size 42.
pub open spec fn h3_answer_write_max() -> int {
    76
}

/// Our own limit on a response's size: a field section or body no frame length can carry (RFC 9000 §16: a varint
/// holds at most 62 bits). The encoded section is at most `fields_size + 2` (`response_wire` states it, so
/// `send_response`'s write is within `h3_resp_write_max`), so this is where `write_response` cannot encode it; or a
/// response whose two frames together cannot be held in memory (`h3_resp_wire_over`: more than `usize::MAX` bytes;
/// ruling G2).
pub open spec fn h3_resp_too_long(r: SpecResponse) -> bool {
    ||| r.headers.len() >= usize::MAX
    ||| fields_size(resp_fields(r)) + 2 > VARINT_MAX
    ||| r.body.len() > VARINT_MAX
    ||| h3_resp_wire_over(r)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# In the closing state, an endpoint retains only enough information to
//# generate a packet containing a CONNECTION_CLOSE frame and to identify
//# packets as belonging to the connection.
//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# This means that integers are encoded on 1, 2, 4, or 8 bytes and can
//# encode 6-, 14-, 30-, or 62-bit values, respectively.
/// When `send_response` may refuse (rule 5): the connection closed (§10.2.1: nothing but CONNECTION_CLOSE); no
/// request to answer on the stream, or its one final response already sent or cancelled (§4.1); a malformed
/// response (§4.1.2, `valid_response`); a field section over the peer's SETTINGS_MAX_FIELD_SECTION_SIZE (§4.2.2's
/// SHOULD NOT, chosen); or a response no frame can carry (`h3_resp_too_long`). A response whose head was already sent
/// with the body to follow has had its one final response (§4.1), so it is refused like a finished one. `fin` false
/// (the body follows in `send_body` calls) does not compare content-length with the first piece (`valid_response_f`).
pub open spec fn allowed_h3_response_err(v: SpecH3, id: u64, r: SpecResponse, fin: bool) -> bool {
    ||| v.v_closed()  // rfc-quantity: v.v_closed(): whether the connection was closed (h3 emitted CloseConnection, its last output): the closing state, in which only CONNECTION_CLOSE is sent (RFC 9000 §10.2.1)
    ||| !v.v_req_answerable(id)  // rfc-quantity: v.v_req_answerable(id): whether stream id carries a delivered request with our sending part open and no response head sent yet, RFC 9114 §4.1's one final response per request on its stream (H3Conn's ReqState: head delivered; send_open cleared by a finished response, STOP_SENDING or a reset; resp_open set by a response head sent with its body to follow)
    ||| !valid_response_f(
        r,
        v.v_req_state(id)->0.is_head,  // rfc-quantity: v.v_req_state(id): the request's state, read only for is_head, whether its method was HEAD, which forbids response content (RFC 9114 §4.1 with RFC 9110 §9.3.2)
        fin,
    )
    ||| !fits_peer(
        v.v_peer_max_field_section(),  // rfc-quantity: v.v_peer_max_field_section(): the peer's SETTINGS_MAX_FIELD_SECTION_SIZE, the last its SETTINGS carried, None before (RFC 9114 §4.2.2, §7.2.4.1)
        fields_size(resp_fields(r)),
    )
    ||| h3_resp_too_long(r)
}

/// `allowed_h3_response_err` is not vacuous: an empty 200 on a stream whose request was delivered, on an open
/// connection with no peer limit, may not be refused.
pub proof fn lemma_allowed_h3_response_err_rejects(v: SpecH3, id: u64, fin: bool)
    requires
        !v.v_closed(),
        v.v_req_answerable(id),
        !v.v_req_state(id)->0.is_head,
        v.v_peer_max_field_section() is None,
    ensures
        !allowed_h3_response_err(v, id, SpecResponse { status: 200, headers: Seq::empty(), body: Seq::empty() }, fin),
{
    let r = SpecResponse { status: 200, headers: Seq::empty(), body: Seq::empty() };
    reveal_with_fuel(fields_size, 2);
    assert(resp_fields(r).drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
}

/// A body piece no frame can carry: more than a varint holds (RFC 9000 §16), or a DATA frame (its header at most 16
/// bytes) the memory cannot hold.
pub open spec fn h3_body_too_long(d: Seq<u8>) -> bool {
    ||| d.len() > VARINT_MAX
    ||| d.len() + 16 > usize::MAX
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# In the closing state, an endpoint retains only enough information to
//# generate a packet containing a CONNECTION_CLOSE frame and to identify
//# packets as belonging to the connection.
/// When `send_body` may refuse (rule 5): the connection closed (RFC 9000 §10.2.1: nothing but CONNECTION_CLOSE); no
/// response head sent on the stream, or its sending part already finished, reset or stopped (RFC 9114 §4.1: DATA
/// follows the one HEADERS of the response, on an open stream); content for a HEAD response (RFC 9110 §9.3.2) or for a
/// response whose status admits none (204, 205, 304: §15.3.5, §15.3.6, §15.4.5); or a piece no frame can carry
/// (`h3_body_too_long`).
pub open spec fn allowed_h3_body_err(v: SpecH3, id: u64, d: Seq<u8>) -> bool {
    ||| v.v_closed()  // rfc-quantity: v.v_closed(): whether the connection was closed (h3 emitted CloseConnection, its last output): the closing state, in which only CONNECTION_CLOSE is sent (RFC 9000 §10.2.1)
    ||| !v.v_req_body_open(id)  // rfc-quantity: v.v_req_body_open(id): whether stream id carries a response whose head was sent with its body to follow and whose sending part is still open, RFC 9114 §4.1's DATA after the one HEADERS of the response (H3Conn's ReqState: resp_open set by send_response without fin; send_open cleared by a finished response, STOP_SENDING or a reset)
    ||| (v.v_req_state(id)->0.is_head && d.len() > 0)  // rfc-quantity: v.v_req_state(id): the request's state, read only for is_head, whether its method was HEAD, which forbids response content (RFC 9114 §4.1 with RFC 9110 §9.3.2)
    ||| (v.v_req_state(id)->0.no_content && d.len() > 0)  // rfc-quantity: v.v_req_state(id): the request's state, read only for no_content, whether the response head sent on the stream had status 204, 205 or 304, which forbids content (RFC 9110 §15.3.5, §15.3.6, §15.4.5)
    ||| h3_body_too_long(d)
}

/// `allowed_h3_body_err` is not vacuous: an empty piece on a stream whose response head was sent, on an open
/// connection, may not be refused, nor any piece a frame can carry when the response admits content. Content where the
/// response admits none (`no_content`) may.
pub proof fn lemma_allowed_h3_body_err_rejects(v: SpecH3, id: u64)
    requires
        !v.v_closed(),
        v.v_req_body_open(id),
    ensures
        !allowed_h3_body_err(v, id, Seq::empty()),
        forall|d: Seq<u8>|
            !v.v_req_state(id)->0.is_head && !v.v_req_state(id)->0.no_content && !h3_body_too_long(d)
                ==> !#[trigger] allowed_h3_body_err(v, id, d),
        forall|d: Seq<u8>|
            v.v_req_state(id)->0.no_content && d.len() > 0 ==> #[trigger] allowed_h3_body_err(v, id, d),
{
}

/// The stream tables' invariant, which `H3Api::lemma_wf` states: request streams are client bidirectional streams
/// (keys 0 mod 4), peer uni streams are 2 mod 4, and a request whose FIN was seen and whose sending part is closed is
/// forgotten (so a request the transport has finished is no longer tracked); a request still received has seen no FIN.
pub open spec fn h3_inv(v: SpecH3) -> bool {
    forall|x: u64|
        (v.v_req_known(x) ==> x % 4 == 0 && !(v.v_req_state(x)->0.fin_seen && !v.v_req_state(x)->0.send_open))
            && (v.v_req_receiving(x) ==> !v.v_req_state(x)->0.fin_seen) && (v.v_uni_known(x) ==> x % 4 == 2)
}

/// The bytes `c` of our control stream, as the peer reads them, open with the control stream type and then one whole
/// SETTINGS frame that carries `our_settings` (RFC 9114 §3.2, §6.2.1, cited at `ctrl_preamble`).
pub open spec fn h3_settings_first(c: Seq<u8>) -> bool {
    &&& rfc_varint_decode(c) == Some((1nat, STREAM_CONTROL))
    &&& rfc_frame_header(c.skip(1)) matches Some((h, ty, len)) && ty == FRAME_SETTINGS && 1 + h + len <= c.len()
        && rfc_frame_payload(ty, c.skip(1).subrange(h as int, h + len)) == Ok::<SpecFrame, u64>(
        SpecFrame::Settings(our_settings()),
    )
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.1
//# Each frame's payload MUST contain exactly the fields identified in its description.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4
//# A SETTINGS frame MUST be sent as the first frame of each control stream (see Section 6.2.1) by each peer,
//# and it MUST NOT be sent subsequently.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.7
//# A server MUST NOT send a MAX_PUSH_ID frame.
/// Our control stream and GOAWAYs, which `H3Api::lemma_wf` states: nothing is written, or our SETTINGS come first and
/// only GOAWAY frames follow; the GOAWAY ids never increase (RFC 9114 §5.2, cited at `nonincreasing`), are client
/// bidirectional stream IDs above every request accepted, and each frame's payload decodes to its id. Opaque: only a
/// caller that needs it pays for its quantifiers.
#[verifier::opaque]
pub open spec fn h3_ctrl_ok(v: SpecH3) -> bool {
    let (c, g, top) = (v.v_ctrl_bytes(), v.v_goaways(), v.v_highest_accepted());
    &&& c.len() == 0 ==> g.len() == 0
    &&& c.len() > 0 ==> c == ctrl_preamble() + goaway_frames(g) && h3_settings_first(c)
    &&& nonincreasing(g)
    &&& top is Some ==> top->0 % 4 == 0
    &&& forall|i: int|
        0 <= i < g.len() ==> (#[trigger] g[i]) % 4 == 0 && (top is Some ==> top->0 < g[i]) && rfc_frame_payload(
            FRAME_GOAWAY,
            spec_varint(g[i]),
        ) == Ok::<SpecFrame, u64>(SpecFrame::Goaway(g[i]))
}

/// Our control stream is short: its preamble, and at most 24 bytes a GOAWAY frame (three varints).
pub proof fn lemma_ctrl_short(v: SpecH3)
    requires
        h3_ctrl_ok(v),
    ensures
        v.v_ctrl_bytes().len() <= 10 + 24 * v.v_goaways().len(),
{
    reveal(h3_ctrl_ok);
    let g = v.v_goaways();
    crate::conn::helpers::lemma_preamble_bytes();
    lemma_goaways_short(g);
}

proof fn lemma_goaways_short(g: Seq<u64>)
    requires
        forall|i: int|
            0 <= i < g.len() ==> rfc_frame_payload(FRAME_GOAWAY, spec_varint(#[trigger] g[i])) == Ok::<SpecFrame, u64>(
                SpecFrame::Goaway(g[i]),
            ),
    ensures
        goaway_frames(g).len() <= 24 * g.len(),
    decreases g.len(),
{
    if g.len() > 0 {
        let d = g.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies rfc_frame_payload(FRAME_GOAWAY, spec_varint(#[trigger] d[i])) == Ok::<
            SpecFrame,
            u64,
        >(SpecFrame::Goaway(d[i])) by {
            assert(d[i] == g[i]);
        }
        lemma_goaways_short(d);
        let p = spec_varint(g[g.len() - 1]);
        lemma_decode_len_bounds(p);
        lemma_varint_len(FRAME_GOAWAY);
        lemma_varint_len(p.len() as u64);
    }
}

/// The streams h3 tracks (ruling QSG-R3): its two tables' entries.
pub open spec fn h3_load(v: SpecH3) -> nat {
    v.rstate.dom().len() + v.uset.len()
}

/// The tables are within the transport's stream credit of each type (the request table finite, so its count bounds
/// any set of its streams: the glue's held heads, C34).
pub open spec fn h3_load_ok(v: SpecH3) -> bool {
    &&& v.rstate.dom().finite()
    &&& v.rstate.dom().len() <= H3_MAX_PEER_STREAMS
    &&& v.uset.len() <= H3_MAX_PEER_UNI
}

/// h3 holds nothing to free beyond its own fixed struct (QSG-R3): no request or uni stream tracked.
pub open spec fn h3_droppable(v: SpecH3) -> bool {
    &&& v.rstate.dom().len() == 0
    &&& v.uset.len() == 0
}

/// h3's teardown (QSG-R3, rule 7's move-aside-and-drain): a droppable h3 is left alone; otherwise h3 is closed (every
/// later call a no-op, as after its own CloseConnection, with no output) and at least one tracked stream is dropped,
/// the others' states kept; the control stream, GOAWAYs, limits and histories stay.
pub open spec fn h3_step_drain(old: SpecH3, new: SpecH3) -> bool {
    &&& h3_droppable(old) ==> new == old
    &&& !h3_droppable(old) ==> {
        &&& new.closed
        &&& new.rstate.submap_of(old.rstate)
        &&& new.uset.subset_of(old.uset)
        &&& h3_load(new) < h3_load(old)
        &&& new == (SpecH3 { closed: true, rstate: new.rstate, uset: new.uset, ..old })
    }
}

/// `vs` is a run of drain steps.
pub open spec fn h3_drained_by(vs: Seq<SpecH3>) -> bool {
    forall|i: int| 0 <= i < vs.len() - 1 ==> #[trigger] h3_step_drain(vs[i], vs[i + 1])
}

/// Liveness of the drain (QSG-R3): a run of more than `h3_load` steps, so of more than
/// `H3_MAX_PEER_STREAMS + H3_MAX_PEER_UNI`
/// (the transport's stream credit per type), ends droppable.
pub proof fn lemma_h3_drain_live(vs: Seq<SpecH3>)
    requires
        vs.len() > 0,
        h3_load_ok(vs[0]),
        h3_drained_by(vs),
    ensures
        vs.len() > h3_load(vs[0]) ==> h3_droppable(vs.last()),
        vs.len() > H3_MAX_PEER_STREAMS + H3_MAX_PEER_UNI ==> h3_droppable(vs.last()),
{
    lemma_h3_drain_count(vs);
}

/// `k` drain steps from `vs[0]`: droppable, or at least `k` streams fewer.
pub proof fn lemma_h3_drain_count(vs: Seq<SpecH3>)
    requires
        vs.len() > 0,
        h3_drained_by(vs),
    ensures
        h3_droppable(vs.last()) || h3_load(vs.last()) + (vs.len() - 1) <= h3_load(vs[0]),
    decreases vs.len(),
{
    if vs.len() > 1 {
        let ws = vs.drop_last();
        assert forall|i: int| 0 <= i < ws.len() - 1 implies #[trigger] h3_step_drain(ws[i], ws[i + 1]) by {
            assert(h3_step_drain(vs[i], vs[i + 1]));
        }
        lemma_h3_drain_count(ws);
        let k = vs.len() - 2;
        assert(h3_step_drain(vs[k], vs[k + 1]));
        assert(ws.last() == vs[k]);
    }
}

/// Cost constants (§7.5: set with headroom; a fill may lower one, never raise it without a ruling): per byte, per
/// call, per tree level (9b5's `L(n) + avl h`).
pub closed spec fn c_h3_byte() -> nat {
    0x100
}

/// Raised from 0x1000 by the coordinator's ruling of 2026-12-03 (F-H3): a call that opens a request stream pays its
/// machine's setup and the reservation for the two HEADERS frames one call can touch (`req_stream::c_rq_call`).
pub closed spec fn c_h3_unit() -> nat {
    0x4000
}

pub closed spec fn c_h3_level() -> nat {
    0x100
}

/// The memory one HTTP/3 connection holds at most (its stream tables and machines; T7), proved by `H3Conn::lemma_mem`
/// (conn/mem.rs): `H3_MAX_PEER_STREAMS` request and `H3_MAX_PEER_UNI` uni streams, each at its machine's most
/// bytes. A field section is decoded as it arrives, so a stream keeps its decoder and decoded lines, not its raw frame.
pub closed spec fn mem_h3() -> nat {
    0x3e_e7c0
}

/// The constants' values, for the layers that compose them (Task 23's cost and memory sums).
pub proof fn lemma_h3_cost_values()
    ensures
        c_h3_byte() == 0x100,
        c_h3_unit() == 0x4000,
        c_h3_level() == 0x100,
        mem_h3() == 0x3e_e7c0,
{
}

/// A call with no input bytes (`new`, `start`, `shutdown`, `on_stream_reset`, `on_stop_sending`) on a state of size `n`.
pub open spec fn x_h3_call(n: nat) -> nat {
    c_h3_unit() + c_h3_level() * (cost_log2(n) + 1)
}

/// The streams h3 tracks at most: what `drain_all` drops.
pub open spec fn h3_drain_most() -> nat {
    (H3_MAX_PEER_STREAMS + H3_MAX_PEER_UNI) as nat
}

/// `drain_all`: one call's charge for each stream h3 may track, on a connection at its memory cap.
pub open spec fn x_h3_drain() -> nat {
    h3_drain_most() * x_h3_call(mem_h3())
}

/// `on_stream_data` (9b5): `c·(d+1) + L(n) + avl h`.
pub open spec fn x_h3_stream_data(d: nat, n: nat) -> nat {
    c_h3_byte() * (d + 1) + x_h3_call(n)
}

/// `send_response`: the response's field section and body are the call's bytes.
pub open spec fn x_h3_send_response(r: SpecResponse, n: nat) -> nat {
    c_h3_byte() * (fields_size(resp_fields(r)) as nat + r.body.len() + 1) + x_h3_call(n)
}

/// `send_body`: the piece is the call's bytes.
pub open spec fn x_h3_send_body(d: nat, n: nat) -> nat {
    c_h3_byte() * (d + 1) + x_h3_call(n)
}

/// The view `new` starts from (`H3Conn::new`'s ensures).
pub open spec fn h3_fresh(v: SpecH3) -> bool {
    &&& !v.v_closed()
    &&& v.v_ctrl_bytes() == Seq::<u8>::empty()
    &&& v.v_goaways() == Seq::<u64>::empty()
    &&& v.v_highest_accepted() is None
    &&& v.v_peer_max_field_section() is None
    &&& v.v_uni_seen() == (SeenUni { control: false, encoder: false, decoder: false })
    &&& forall|id: u64| !v.v_req_known(id) && !v.v_uni_known(id)
}

/// Each call's output list ensures its slots (`cap()`), so the caller can charge the list's drop (`cap() + 1`, ruling 13).
pub trait H3Api: Sized {
    spec fn view(&self) -> SpecH3;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    /// What callers may use of `wf`.
    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.mem_len() <= mem_h3(),
            h3_inv(self.view()),
            h3_ctrl_ok(self.view()),
            h3_load_ok(self.view()),
            // each critical stream the client opened is one, and the first of its type (RFC 9114 §6.2.1, RFC 9204 §4.2)
            crate::api_spec::h3_refused::h3_seen_ok(self.view()),
            // the limit kept of the client is what its SETTINGS say (RFC 9114 §7.2.4.1)
            crate::api_spec::h3_limit::h3_lim_ok(self.view()),
            // a request answered as a HEAD is one (RFC 9110 §9.3.2)
            crate::api_spec::h3_verb::h3_verb_ok(self.view()),
    ;

    /// h3's teardown (ruling QSG-R3; docs/rca/2026-12-29-closed-drained-one-entry-a-pump.md): closes h3 and drops
    /// every tracked stream, a constant number of
    /// them (the stream credit), so at a constant cost.
    fn drain_all(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3_drain(),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            final(self).wf(),
            h3_step_drain(old(self).view(), final(self).view()),
            h3_droppable(final(self).view()),
            old(b).n() - final(b).n() <= x_h3_drain(),
    ;

    /// Whether h3 tracks no stream (ruling QSG-R3: what the glue's backlog getter reads).
    fn is_droppable(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3_call(self.mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            r == h3_droppable(self.view()),
            old(b).n() - final(b).n() <= x_h3_call(self.mem_len()),
    ;

    /// Drops an h3 that tracks no stream, in constant time (rule 7; ruling QSG-R3).
    fn drop_empty(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            h3_droppable(self.view()),
            old(b).n() >= x_h3_call(self.mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() <= x_h3_call(self.mem_len()),
    ;

    fn new(Tracked(b): Tracked<&mut Budget>) -> (r: Self)
        requires
            old(b).n() >= x_h3_call(0),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            r.wf(),
            h3_fresh(r.view()),
            old(b).n() - final(b).n() <= x_h3_call(0),
    ;

    /// Opens our control stream (SETTINGS).
    fn start(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3_call(old(self).mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_start(),
            final(self).wf(),
            r.wf(),
            r.cap() == 1,
            //= https://www.rfc-editor.org/rfc/rfc9114#section-3.2
            //# After the QUIC connection is
            //# established, a SETTINGS frame MUST be sent by each endpoint as the
            //# initial frame of their respective HTTP control stream.
            //= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
            //# Each side MUST initiate a single control stream at the beginning of
            //# the connection and send its SETTINGS frame as the first frame on this
            //# stream.
            h3_step_start(old(self).view(), final(self).view(), Seq::empty(), r@),
            h3_close_codes_ok(outs_view(r@)),
            h3_writes_le(outs_view(r@), h3_ctrl_write_max()),
            h3_writes_new(old(self).view(), final(self).view(), outs_view(r@)),
            h3_writes_only(outs_view(r@), 3),
            old(b).n() - final(b).n() <= x_h3_call(old(self).mem_len()),
    ;

    /// GOAWAY (RFC 9114 §5.2).
    fn shutdown(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3_call(old(self).mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_shutdown(),
            final(self).wf(),
            r.wf(),
            r.cap() == 2,
            h3_step_shutdown(old(self).view(), final(self).view(), Seq::empty(), r@),
            h3_close_codes_ok(outs_view(r@)),
            h3_writes_le(outs_view(r@), h3_ctrl_write_max()),
            old(b).n() - final(b).n() <= x_h3_call(old(self).mem_len()),
    ;

    fn on_stream_data(&mut self, stream_id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r:
        CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3_stream_data(data@.len() as nat, old(self).mem_len()),
            // The transport admits at most H3_MAX_PEER_STREAMS and H3_MAX_PEER_UNI open peer streams (RFC 9000 §4.6; ruling
            // G1): a stream h3 does not track yet fits under that count.
            stream_id % 4 == 0 && !old(self).view().v_req_known(stream_id) ==> old(self).view().v_req_count()
                < H3_MAX_PEER_STREAMS,
            stream_id % 4 == 2 && !old(self).view().v_uni_known(stream_id) ==> old(self).view().v_uni_count()
                < H3_MAX_PEER_UNI,
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_data(data@.len() as nat),
            final(self).wf(),
            r.wf(),
            r.cap() == MAX_OUTS,
            r@.len() <= MAX_OUTS,
            //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
            //# On a given stream, receipt of multiple requests or receipt of an additional HTTP
            //# response following a final HTTP response MUST be treated as malformed.
            //= https://www.rfc-editor.org/rfc/rfc9114#section-4.3
            //# Any request or response that contains a pseudo-header field that appears in a header
            //# section after a regular header field MUST be treated as malformed.
            //= https://www.rfc-editor.org/rfc/rfc9114#section-9
            //# Implementations MUST discard data or abort reading on unidirectional streams that
            //# have unknown or unsupported types.
            //= https://www.rfc-editor.org/rfc/rfc9110#section-5.3
            //# A server MUST NOT apply a request to the target resource until it receives the
            //# entire request header section, since later header field lines might include
            //# conditionals, authentication credentials, or deliberately misleading duplicate
            //# header fields that could impact request processing.
            //= https://www.rfc-editor.org/rfc/rfc9110#section-5.5
            //# Field values containing CR, LF, or NUL characters are invalid and dangerous, due to
            //# the varying ways that implementations might parse and interpret those characters; a
            //# recipient of CR, LF, or NUL within a field value MUST either reject the message or
            //# replace each of those characters with SP before further processing or forwarding of
            //# that message.
            //= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
            //# Since there is no predefined limit to the length of content, a recipient MUST
            //# anticipate potentially large decimal numerals and prevent parsing errors due to
            //# integer conversion overflows or precision loss due to integer conversion (Section
            //# 17.5).
            h3_step_on_stream_data(old(self).view(), final(self).view(), stream_id, data@, fin, Seq::empty(), r@),
            // C7: a violation the RFC says MUST close closes, with its code.
            h3_must_close(old(self).view(), final(self).view(), stream_id, data@, fin, outs_view(r@)),
            // C8, its converse: each close, reset and STOP_SENDING has a reason in what the peer's streams delivered.
            h3_refused(old(self).view(), stream_id, data@, fin, outs_view(r@)),
            // A request handed out is the one its stream's bytes carry, and later bytes leave it so.
            h3_heads_ok(final(self).view(), outs_view(r@)),
            h3_head_kept(old(self).view(), final(self).view(), stream_id),
            h3_close_codes_ok(outs_view(r@)),
            h3_writes_le(outs_view(r@), h3_answer_write_max()),
            h3_writes_new(old(self).view(), final(self).view(), outs_view(r@)),
            h3_writes_only(outs_view(r@), stream_id),
            h3_resets_only(outs_view(r@), stream_id),
            h3_kept(old(self).view(), final(self).view(), stream_id, fin),
            h3_fed_kept(old(self).view(), final(self).view(), stream_id, fin),
            old(b).n() - final(b).n() <= x_h3_stream_data(data@.len() as nat, old(self).mem_len()),
    ;

    fn on_stream_reset(&mut self, stream_id: u64, code: u64, unread: bool, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3_call(old(self).mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_small(),
            final(self).wf(),
            r.wf(),
            r.cap() == MAX_OUTS,
            r@.len() <= MAX_OUTS,
            h3_step_on_stream_reset(old(self).view(), final(self).view(), stream_id, code, unread, Seq::empty(), r@),
            h3_close_codes_ok(outs_view(r@)),
            h3_writes_le(outs_view(r@), 0),
            h3_writes_new(old(self).view(), final(self).view(), outs_view(r@)),
            h3_writes_only(outs_view(r@), stream_id),
            h3_resets_only(outs_view(r@), stream_id),
            old(b).n() - final(b).n() <= x_h3_call(old(self).mem_len()),
    ;

    fn on_stop_sending(&mut self, stream_id: u64, code: u64, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<Output>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3_call(old(self).mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_small(),
            final(self).wf(),
            r.wf(),
            r.cap() == MAX_OUTS,
            r@.len() <= MAX_OUTS,
            h3_step_on_stop_sending(old(self).view(), final(self).view(), stream_id, code, Seq::empty(), r@),
            h3_close_codes_ok(outs_view(r@)),
            h3_writes_le(outs_view(r@), 0),
            h3_writes_new(old(self).view(), final(self).view(), outs_view(r@)),
            h3_writes_only(outs_view(r@), stream_id),
            h3_resets_only(outs_view(r@), stream_id),
            h3_kept(old(self).view(), final(self).view(), stream_id, false),
            old(b).n() - final(b).n() <= x_h3_call(old(self).mem_len()),
    ;

    /// Whether the connection tracks stream `stream_id` (a request or a peer uni stream), the h3 side of the glue's
    /// stream release (ruling H34-R1). O(log n).
    fn tracked(&self, stream_id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3_call(self.mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            r == (self.view().v_req_known(stream_id) || self.view().v_uni_known(stream_id)),
            old(b).n() - final(b).n() <= x_h3_call(self.mem_len()),
    ;

    /// Whether request stream `stream_id` may still be given its one final response (`v_req_answerable`): the glue
    /// holds a request head only while it is (C34, ruling COORD-R6). O(log n).
    fn answerable(&self, stream_id: u64, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_h3_call(self.mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            r == self.view().v_req_answerable(stream_id),
            old(b).n() - final(b).n() <= x_h3_call(self.mem_len()),
    ;

    /// The response head to request stream `stream_id`, with `resp.body` as the first piece of its body (one HEADERS
    /// frame, and a DATA frame if the body is not empty, in one write; ruling H34-R5, as quiche's `send_response`
    /// and quinn's `send_response`). With `fin` the response is complete (`one_response_f`); without it the sending
    /// part stays open for `send_body`.
    fn send_response(&mut self, stream_id: u64, resp: &Response, fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_h3_send_response(resp@, old(self).mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_respond(fields_size(resp_fields(resp@)) as nat + resp@.body.len()),
            final(self).wf(),
            r.1.wf(),
            r.1.cap() == 1,
            //= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
            //# Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for HTTP/3; the
            //# Transfer-Encoding header field MUST NOT be used.
            //= https://www.rfc-editor.org/rfc/rfc9114#section-4.2
            //# Characters in field names MUST be converted to lowercase prior to their encoding.
            //= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
            //# A server MUST NOT send a Content-Length header field in any response with a status
            //# code of 1xx (Informational) or 204 (No Content).
            h3_step_send_response(old(self).view(), final(self).view(), stream_id, resp@, fin, Seq::empty(), r.1@, r.0),
            r.0 is Err ==> allowed_h3_response_err(old(self).view(), stream_id, resp@, fin),
            h3_close_codes_ok(outs_view(r.1@)),
            h3_writes_le(outs_view(r.1@), h3_resp_write_max(resp@)),
            // Ruling H34F-R20: a request stream is forgotten only once its FIN was seen (as `on_stop_sending`).
            h3_kept(old(self).view(), final(self).view(), stream_id, false),
            old(b).n() - final(b).n() <= x_h3_send_response(resp@, old(self).mem_len()),
    ;

    /// One more piece of the body of request stream `stream_id`'s response, as one DATA frame (none if empty) in one
    /// write, with FIN if `fin` (ruling H34-R5, as quiche's `send_body` and quinn's `send_data`).
    fn send_body(&mut self, stream_id: u64, data: &[u8], fin: bool, Tracked(b): Tracked<&mut Budget>) -> (r: (
        Result<(), ()>,
        CapVec<Output>,
    ))
        requires
            old(self).wf(),
            old(b).n() >= x_h3_send_body(data@.len() as nat, old(self).mem_len()),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() <= old(b).asked() + m_h3_body(data@.len() as nat),
            final(self).wf(),
            r.1.wf(),
            r.1.cap() == 1,
            h3_step_send_body(old(self).view(), final(self).view(), stream_id, data@, fin, Seq::empty(), r.1@, r.0),
            r.0 is Err ==> allowed_h3_body_err(old(self).view(), stream_id, data@),
            h3_close_codes_ok(outs_view(r.1@)),
            h3_writes_le(outs_view(r.1@), h3_body_write_max(data@.len() as nat)),
            // Ruling H34F-R20: a request stream is forgotten only once its FIN was seen (as `on_stop_sending`).
            h3_kept(old(self).view(), final(self).view(), stream_id, false),
            old(b).n() - final(b).n() <= x_h3_send_body(data@.len() as nat, old(self).mem_len()),
    ;
}

/// A closed connection's view: every call on it is a no-op.
pub open spec fn h3_closed_view() -> SpecH3 {
    SpecH3 {
        closed: true,
        ctrl: Seq::empty(),
        goaways: Seq::empty(),
        highest: None,
        peer_fs: None,
        rstate: Map::empty(),
        rhist: Map::empty(),
        buffered: Map::empty(),
        uset: Set::empty(),
        uhist: Map::empty(),
        seen: SeenUni { control: false, encoder: false, decoder: false },
    }
}

/// `H3Api` is satisfiable (design §7.3): `new`'s view exists, and on a closed connection every method, on every
/// input, is met by the unchanged view with no output (a refused response for `send_response`).
#[allow(non_snake_case)]
pub proof fn sat_H3Api(stream_id: u64, data: Seq<u8>, fin: bool, code: u64, resp: SpecResponse) -> (r: (SpecH3, SpecH3))
    ensures
        h3_fresh(r.0),
        r.0.v_req_count() == 0,
        r.0.v_uni_count() == 0,
        0 < H3_MAX_PEER_STREAMS,
        0 < H3_MAX_PEER_UNI,
        h3_step_start(r.1, r.1, Seq::empty(), Seq::empty()),
        h3_step_shutdown(r.1, r.1, Seq::empty(), Seq::empty()),
        h3_step_on_stream_data(r.1, r.1, stream_id, data, fin, Seq::empty(), Seq::empty()),
        h3_must_close(r.1, r.1, stream_id, data, fin, outs_view(Seq::empty())),
        h3_refused(r.1, stream_id, data, fin, outs_view(Seq::empty())),
        h3_heads_ok(r.1, outs_view(Seq::empty())),
        h3_head_kept(r.1, r.1, stream_id),
        h3_step_on_stream_reset(r.1, r.1, stream_id, code, false, Seq::empty(), Seq::empty()),
        h3_step_on_stop_sending(r.1, r.1, stream_id, code, Seq::empty(), Seq::empty()),
        h3_step_send_response(r.1, r.1, stream_id, resp, fin, Seq::empty(), Seq::empty(), Err(())),
        allowed_h3_response_err(r.1, stream_id, resp, fin),
        h3_step_send_body(r.1, r.1, stream_id, data, fin, Seq::empty(), Seq::empty(), Err(())),
        allowed_h3_body_err(r.1, stream_id, data),
        h3_inv(r.0),
        h3_inv(r.1),
        h3_ctrl_ok(r.0),
        h3_ctrl_ok(r.1),
        h3_close_codes_ok(outs_view(Seq::empty())),
        h3_writes_le(outs_view(Seq::empty()), 0),
        h3_writes_new(r.1, r.1, outs_view(Seq::empty())),
        h3_writes_only(outs_view(Seq::empty()), stream_id),
        h3_resets_only(outs_view(Seq::empty()), stream_id),
        h3_kept(r.1, r.1, stream_id, fin),
        h3_kept(r.1, r.1, stream_id, false),
        h3_fed_kept(r.1, r.1, stream_id, fin),
{
    reveal(h3_must_close);
    reveal(h3_refused);
    reveal(h3_ctrl_ok);
    let c = h3_closed_view();
    let f = SpecH3 { closed: false, ..c };
    assert(outs_view(Seq::<Output>::empty()) =~= Seq::<SpecOutput>::empty());
    assert(Seq::<Output>::empty().skip(0) =~= Seq::<Output>::empty());
    assert(c.v_ctrl_bytes() + Seq::<u8>::empty() =~= c.v_ctrl_bytes());
    assert(c.v_goaways().take(0) =~= c.v_goaways());
    (f, c)
}

} // verus!
