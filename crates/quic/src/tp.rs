//! QUIC transport parameters (RFC 9000 §7.4, §18): the client's, as a server receives them,
//! and the server's own.
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::*;

use crate::mem::exact_copy;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use h3::frame::put_varint_c;
use h3::frame::ids_have_dup;
#[cfg(verus_keep_ghost)]
use h3::frame::{c_dup, c_sort, clog2, lemma_clog2_mono};

use crate::ack::*;
use crate::codes::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::frame::*;
use crate::header::*;

verus! {

/// The transport parameters of one endpoint. An absent parameter holds its RFC default.
#[cfg_attr(feature = "test-support", derive(PartialEq, Eq))]
pub struct TransportParams {
    pub original_destination_connection_id: Option<Vec<u8>>,
    pub max_idle_timeout: u64,
    pub stateless_reset_token: Option<[u8; 16]>,
    pub max_udp_payload_size: u64,
    pub initial_max_data: u64,
    pub initial_max_stream_data_bidi_local: u64,
    pub initial_max_stream_data_bidi_remote: u64,
    pub initial_max_stream_data_uni: u64,
    pub initial_max_streams_bidi: u64,
    pub initial_max_streams_uni: u64,
    pub ack_delay_exponent: u64,
    pub max_ack_delay: u64,
    pub disable_active_migration: bool,
    pub active_connection_id_limit: u64,
    /// Absence is an error (§7.3), which the connection layer checks.
    pub initial_source_connection_id: Option<Vec<u8>>,
    /// The Source Connection ID of the Retry this connection followed (§7.3).
    pub retry_source_connection_id: Option<Vec<u8>>,
}

impl TransportParams {
    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one).
    pub open spec fn drop_work(&self) -> nat {
        let TransportParams {
            original_destination_connection_id: _odcid,
            max_idle_timeout: _,
            stateless_reset_token: _,
            max_udp_payload_size: _,
            initial_max_data: _,
            initial_max_stream_data_bidi_local: _,
            initial_max_stream_data_bidi_remote: _,
            initial_max_stream_data_uni: _,
            initial_max_streams_bidi: _,
            initial_max_streams_uni: _,
            ack_delay_exponent: _,
            max_ack_delay: _,
            disable_active_migration: _,
            active_connection_id_limit: _,
            initial_source_connection_id: _iscid,
            retry_source_connection_id: _rscid,
        } = *self;
        // `original_destination_connection_id`
        1
        // `initial_source_connection_id`
        + 1
        // `retry_source_connection_id`
        + 1
    }

    /// The heap bytes it owns, a term per buffer, each at its length (premise (vi)); no `..`, as `drop_work`.
    pub open spec fn mem_len(&self) -> nat {
        let TransportParams {
            original_destination_connection_id: odcid,
            max_idle_timeout: _,
            stateless_reset_token: _,
            max_udp_payload_size: _,
            initial_max_data: _,
            initial_max_stream_data_bidi_local: _,
            initial_max_stream_data_bidi_remote: _,
            initial_max_stream_data_uni: _,
            initial_max_streams_bidi: _,
            initial_max_streams_uni: _,
            ack_delay_exponent: _,
            max_ack_delay: _,
            disable_active_migration: _,
            active_connection_id_limit: _,
            initial_source_connection_id: iscid,
            retry_source_connection_id: rscid,
        } = *self;
        opt_vec_len(odcid) + opt_vec_len(iscid) + opt_vec_len(rscid)
    }

    /// Connection IDs within their limit (RFC 9000 §17.2) bound it.
    pub proof fn lemma_mem(&self)
        requires
            tp_cids_ok(self@),
        ensures
            self.mem_len() <= tp_mem_max(),
    {
    }
}

pub open spec fn opt_vec_len(o: Option<Vec<u8>>) -> nat {
    match o {
        Some(v) => v@.len(),
        None => 0,
    }
}

/// Every connection ID the parameters carry is at most `MAX_CID_LEN` long.
pub open spec fn tp_cids_ok(t: SpecTp) -> bool {
    &&& t.original_destination_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN
    &&& t.initial_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN
    &&& t.retry_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN
}

/// The most heap bytes a `TransportParams` owns: its three connection IDs.
pub open spec fn tp_mem_max() -> nat {
    3 * (MAX_CID_LEN as nat)
}

/// One parameter applied keeps them so (`rfc_tp_value` takes no longer one).
pub proof fn lemma_apply_cids(id: u64, v: Seq<u8>, from_client: bool, t: SpecTp, seen: u32)
    requires
        tp_cids_ok(t),
    ensures
        rfc_tp_apply(id, v, from_client, t, seen) matches Some((t2, _)) ==> tp_cids_ok(t2),
{
}

pub struct SpecTp {
    pub original_destination_connection_id: Option<Seq<u8>>,
    pub max_idle_timeout: u64,
    pub stateless_reset_token: Option<Seq<u8>>,
    pub max_udp_payload_size: u64,
    pub initial_max_data: u64,
    pub initial_max_stream_data_bidi_local: u64,
    pub initial_max_stream_data_bidi_remote: u64,
    pub initial_max_stream_data_uni: u64,
    pub initial_max_streams_bidi: u64,
    pub initial_max_streams_uni: u64,
    pub ack_delay_exponent: u64,
    pub max_ack_delay: u64,
    pub disable_active_migration: bool,
    pub active_connection_id_limit: u64,
    pub initial_source_connection_id: Option<Seq<u8>>,
    pub retry_source_connection_id: Option<Seq<u8>>,
}

impl View for TransportParams {
    type V = SpecTp;

    open spec fn view(&self) -> SpecTp {
        SpecTp {
            original_destination_connection_id: match &self.original_destination_connection_id {
                Some(c) => Some(c@),
                None => None,
            },
            max_idle_timeout: self.max_idle_timeout,
            stateless_reset_token: match self.stateless_reset_token {
                Some(k) => Some(k@),
                None => None,
            },
            max_udp_payload_size: self.max_udp_payload_size,
            initial_max_data: self.initial_max_data,
            initial_max_stream_data_bidi_local: self.initial_max_stream_data_bidi_local,
            initial_max_stream_data_bidi_remote: self.initial_max_stream_data_bidi_remote,
            initial_max_stream_data_uni: self.initial_max_stream_data_uni,
            initial_max_streams_bidi: self.initial_max_streams_bidi,
            initial_max_streams_uni: self.initial_max_streams_uni,
            ack_delay_exponent: self.ack_delay_exponent,
            max_ack_delay: self.max_ack_delay,
            disable_active_migration: self.disable_active_migration,
            active_connection_id_limit: self.active_connection_id_limit,
            initial_source_connection_id: match &self.initial_source_connection_id {
                Some(c) => Some(c@),
                None => None,
            },
            retry_source_connection_id: match &self.retry_source_connection_id {
                Some(c) => Some(c@),
                None => None,
            },
        }
    }
}

// =============================================================================
// RFC 9000 transcription
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# Transport parameters have a
//# default value of 0 if the transport parameter is absent, unless
//# otherwise stated.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# If this value is absent, a
//# default value of 3 is assumed (indicating a multiplier of 8).
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# If this value is absent, a default of 25 milliseconds is
//# assumed.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# If
//# this transport parameter is absent, a default of 2 is assumed.
/// The parameters of a peer that sent none.
pub open spec fn spec_default_tp() -> SpecTp {
    SpecTp {
        original_destination_connection_id: None,
        max_idle_timeout: 0,
        stateless_reset_token: None,
        max_udp_payload_size: 65527,
        initial_max_data: 0,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 0,
        initial_max_stream_data_uni: 0,
        initial_max_streams_bidi: 0,
        initial_max_streams_uni: 0,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: false,
        active_connection_id_limit: 2,
        initial_source_connection_id: None,
        retry_source_connection_id: None,
    }
}

/// The parameters whose value is one varint.
pub open spec fn is_int_tp(id: u64) -> bool {
    id == TP_MAX_IDLE_TIMEOUT || (TP_MAX_UDP_PAYLOAD_SIZE <= id && id <= TP_MAX_ACK_DELAY) || id
        == TP_ACTIVE_CONNECTION_ID_LIMIT
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# The default for this parameter is the maximum permitted UDP
//# payload of 65527.  Values below 1200 are invalid.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# Values above 20 are invalid.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# Values of 2^14 or greater are invalid.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# The value of the
//# active_connection_id_limit parameter MUST be at least 2.  An
//# endpoint that receives a value less than 2 MUST close the
//# connection with an error of type TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# If a max_streams transport parameter or a MAX_STREAMS frame is
//# received with a value greater than 2^60, this would allow a maximum
//# stream ID that cannot be expressed as a variable-length integer; see
//# Section 16.  If either is received, the connection MUST be closed
//# immediately with a connection error of type TRANSPORT_PARAMETER_ERROR
//# if the offending value was received in a transport parameter or of
//# type FRAME_ENCODING_ERROR if it was received in a frame; see
//# Section 10.2.
/// Whether integer parameter `id` may hold `x`.
pub open spec fn tp_int_valid(id: u64, x: u64) -> bool {
    &&& id == TP_MAX_UDP_PAYLOAD_SIZE ==> x >= 1200
    &&& id == TP_ACK_DELAY_EXPONENT ==> x <= 20
    &&& id == TP_MAX_ACK_DELAY ==> x < MAX_ACK_DELAY_LIMIT
    &&& id == TP_ACTIVE_CONNECTION_ID_LIMIT ==> x >= 2
    &&& (id == TP_INITIAL_MAX_STREAMS_BIDI || id == TP_INITIAL_MAX_STREAMS_UNI) ==> x
        <= MAX_STREAMS_LIMIT
}

/// `t` with integer parameter `id` set to `x`.
pub open spec fn spec_set_int(t: SpecTp, id: u64, x: u64) -> SpecTp {
    if id == TP_MAX_IDLE_TIMEOUT {
        SpecTp { max_idle_timeout: x, ..t }
    } else if id == TP_MAX_UDP_PAYLOAD_SIZE {
        SpecTp { max_udp_payload_size: x, ..t }
    } else if id == TP_INITIAL_MAX_DATA {
        SpecTp { initial_max_data: x, ..t }
    } else if id == TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL {
        SpecTp { initial_max_stream_data_bidi_local: x, ..t }
    } else if id == TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE {
        SpecTp { initial_max_stream_data_bidi_remote: x, ..t }
    } else if id == TP_INITIAL_MAX_STREAM_DATA_UNI {
        SpecTp { initial_max_stream_data_uni: x, ..t }
    } else if id == TP_INITIAL_MAX_STREAMS_BIDI {
        SpecTp { initial_max_streams_bidi: x, ..t }
    } else if id == TP_INITIAL_MAX_STREAMS_UNI {
        SpecTp { initial_max_streams_uni: x, ..t }
    } else if id == TP_ACK_DELAY_EXPONENT {
        SpecTp { ack_delay_exponent: x, ..t }
    } else if id == TP_MAX_ACK_DELAY {
        SpecTp { max_ack_delay: x, ..t }
    } else {
        SpecTp { active_connection_id_limit: x, ..t }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# This parameter is
//# a sequence of 16 bytes.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# This
//# parameter is a zero-length value.
/// `t` with known parameter `id` (not 0x0d) set from value `v`; `None` when `v` is
/// not a valid value for `id`. An integer value must be exactly one varint, of any length.
pub open spec fn rfc_tp_value(id: u64, v: Seq<u8>, t: SpecTp) -> Option<SpecTp> {
    if is_int_tp(id) {
        match rfc_varint_decode(v) {
            Some((n, x)) => if n == v.len() && tp_int_valid(id, x) {
                Some(spec_set_int(t, id, x))
            } else {
                None
            },
            None => None,
        }
    } else if id == TP_DISABLE_ACTIVE_MIGRATION {
        if v.len() == 0 {
            Some(SpecTp { disable_active_migration: true, ..t })
        } else {
            None
        }
    } else if id == TP_STATELESS_RESET_TOKEN {
        if v.len() == RESET_TOKEN_LEN {
            Some(SpecTp { stateless_reset_token: Some(v), ..t })
        } else {
            None
        }
    } else if id == TP_ORIGINAL_DESTINATION_CONNECTION_ID {
        if v.len() <= MAX_CID_LEN {
            Some(SpecTp { original_destination_connection_id: Some(v), ..t })
        } else {
            None
        }
    } else if id == TP_INITIAL_SOURCE_CONNECTION_ID {
        if v.len() <= MAX_CID_LEN {
            Some(SpecTp { initial_source_connection_id: Some(v), ..t })
        } else {
            None
        }
    } else if id == TP_RETRY_SOURCE_CONNECTION_ID {
        if v.len() <= MAX_CID_LEN {
            Some(SpecTp { retry_source_connection_id: Some(v), ..t })
        } else {
            None
        }
    } else {
        None
    }
}

/// The seen-mask bit of known parameter `id` (at most 0x10).
pub open spec fn tp_bit(id: u64) -> u32 {
    1u32 << (id as u32)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST NOT send a parameter more than once in a given
//# transport parameters extension.  An endpoint SHOULD treat receipt of
//# duplicate transport parameters as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# A client MUST NOT include any server-only transport parameter:
//# original_destination_connection_id, preferred_address,
//# retry_source_connection_id, or stateless_reset_token.  A server MUST
//# treat receipt of any of these transport parameters as a connection
//# error of type TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# This transport parameter MUST NOT be sent
//# by a client but MAY be sent by a server.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4.2
//# An endpoint MUST ignore transport parameters that it does
//# not support.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.1
//# Transport parameters with an identifier of the form "31 * N + 27"
//# for integer values of N are reserved to exercise the requirement
//# that unknown transport parameters be ignored.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.1
//# These transport parameters
//# have no semantics and can carry arbitrary values.
/// One parameter `id` with value `v` applied to `t`, whose known IDs seen so far are the
/// bits of `seen`; `None` is TRANSPORT_PARAMETER_ERROR. Any ID above 0x10 is ignored,
/// including every reserved `31 * N + 27` (`rfc_tp_from` refuses a repeated one, §7.4). With `from_client == false` this only reads
/// back our own parameters: 0x0d is refused because we never send it. That is
/// stricter than §18.2 for a real server's parameters, so do not use it as a client.
pub open spec fn rfc_tp_apply(id: u64, v: Seq<u8>, from_client: bool, t: SpecTp, seen: u32) -> Option<
    (SpecTp, u32),
> {
    if id > TP_RETRY_SOURCE_CONNECTION_ID {
        Some((t, seen))
    } else if seen & tp_bit(id) != 0 {
        None
    } else if id == TP_PREFERRED_ADDRESS || (from_client && (id == TP_RETRY_SOURCE_CONNECTION_ID || id
        == TP_ORIGINAL_DESTINATION_CONNECTION_ID || id == TP_STATELESS_RESET_TOKEN)) {
        None
    } else {
        match rfc_tp_value(id, v, t) {
            Some(t2) => Some((t2, seen | tp_bit(id))),
            None => None,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-18
//# Each transport parameter is encoded as an (identifier, length, value)
//# tuple, as shown in Figure 21:
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18
//# The Transport Parameter Length field contains the length of the
//# Transport Parameter Value field in bytes.
/// The unknown IDs (above 0x10) so far, with `id` added when it is one.
pub open spec fn tp_unk_next(id: u64, unk: Seq<u64>) -> Seq<u64> {
    if id > TP_RETRY_SOURCE_CONNECTION_ID {
        unk.push(id)
    } else {
        unk
    }
}

/// `s` holds a value twice. Opaque: callers reason through `lemma_dup_push` and the empty list.
#[verifier::opaque]
pub open spec fn tp_dup(s: Seq<u64>) -> bool {
    exists|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() && s[i] == s[j]
}

/// The parameters from offset `p` to the end of `b`, applied to `t` with mask `seen`; `unk` lists the unknown
/// IDs before `p`, and one repeated at the end is an error (§7.4, with the known IDs' check in `rfc_tp_apply`).
pub open spec fn rfc_tp_from(
    b: Seq<u8>,
    p: int,
    from_client: bool,
    t: SpecTp,
    seen: u32,
    unk: Seq<u64>,
) -> Result<SpecTp, u64>
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
    via tp_from_decreases
{
    if p >= b.len() {
        if tp_dup(unk) {
            Err(TRANSPORT_PARAMETER_ERROR)
        } else {
            Ok(t)
        }
    } else {
        match rfc_vint(b, p) {
            None => Err(TRANSPORT_PARAMETER_ERROR),
            Some((id, q)) => match rfc_vint(b, q) {
                None => Err(TRANSPORT_PARAMETER_ERROR),
                Some((len, r)) => match rfc_bytes(b, r, len as int) {
                    None => Err(TRANSPORT_PARAMETER_ERROR),
                    Some((v, s)) => match rfc_tp_apply(id, v, from_client, t, seen) {
                        None => Err(TRANSPORT_PARAMETER_ERROR),
                        Some((t2, seen2)) => rfc_tp_from(b, s, from_client, t2, seen2, tp_unk_next(id, unk)),
                    },
                },
            },
        }
    }
}

#[verifier::decreases_by]
proof fn tp_from_decreases(b: Seq<u8>, p: int, from_client: bool, t: SpecTp, seen: u32, unk: Seq<u64>) {
    lemma_decode_len_bounds(b.skip(p));
    if let Some((n, _)) = rfc_varint_decode(b.skip(p)) {
        lemma_decode_len_bounds(b.skip(p + n));
    }
}

/// Parameters in error have one code.
pub proof fn lemma_tp_code(b: Seq<u8>, p: int, from: bool, t: SpecTp, seen: u32, unk: Seq<u64>)
    ensures
        rfc_tp_from(b, p, from, t, seen, unk) matches Err(e) ==> e == TRANSPORT_PARAMETER_ERROR,
    decreases (if p < b.len() { b.len() - p } else { 0 }),
{
    if p < b.len() {
        lemma_decode_len_bounds(b.skip(p));
        if let Some((n, _)) = rfc_varint_decode(b.skip(p)) {
            lemma_decode_len_bounds(b.skip(p + n));
        }
        if let Some((id, q)) = rfc_vint(b, p) {
            if let Some((len, r)) = rfc_vint(b, q) {
                if let Some((v, s)) = rfc_bytes(b, r, len as int) {
                    if let Some((t2, seen2)) = rfc_tp_apply(id, v, from, t, seen) {
                        lemma_tp_code(b, s, from, t2, seen2, tp_unk_next(id, unk));
                    }
                }
            }
        }
    }
}

/// A peer's transport parameters extension value, as a server (`from_client`) receives it.
pub open spec fn rfc_transport_params(b: Seq<u8>, from_client: bool) -> Result<SpecTp, u64> {
    rfc_tp_from(b, 0, from_client, spec_default_tp(), 0, Seq::empty())
}

// =============================================================================
// Serialization specs
// =============================================================================

/// The parameters a server may send: both connection IDs, a reset token, a Retry's Source
/// Connection ID if any, and every value valid. The token length is implied by the exec array type; a spec value has to
/// state it.
pub open spec fn server_tp_wf(p: SpecTp) -> bool {
    &&& p.original_destination_connection_id matches Some(c) && c.len() <= MAX_CID_LEN
    &&& p.initial_source_connection_id matches Some(c) && c.len() <= MAX_CID_LEN
    &&& p.retry_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN
    &&& p.stateless_reset_token matches Some(k) && k.len() == RESET_TOKEN_LEN
    &&& p.max_idle_timeout <= VARINT_MAX
    &&& p.max_udp_payload_size <= VARINT_MAX
    &&& p.initial_max_data <= VARINT_MAX
    &&& p.initial_max_stream_data_bidi_local <= VARINT_MAX
    &&& p.initial_max_stream_data_bidi_remote <= VARINT_MAX
    &&& p.initial_max_stream_data_uni <= VARINT_MAX
    &&& p.initial_max_streams_bidi <= VARINT_MAX
    &&& p.initial_max_streams_uni <= VARINT_MAX
    &&& p.ack_delay_exponent <= VARINT_MAX
    &&& p.max_ack_delay <= VARINT_MAX
    &&& p.active_connection_id_limit <= VARINT_MAX
    &&& p.max_udp_payload_size >= 1200
    &&& p.ack_delay_exponent <= 20
    &&& p.max_ack_delay < MAX_ACK_DELAY_LIMIT
    &&& p.active_connection_id_limit >= 2
    &&& p.initial_max_streams_bidi <= MAX_STREAMS_LIMIT
    &&& p.initial_max_streams_uni <= MAX_STREAMS_LIMIT
}

/// One parameter: ID, Length, Value.
pub open spec fn spec_tp_entry(id: u64, v: Seq<u8>) -> Seq<u8> {
    spec_varint(id) + spec_varint(v.len() as u64) + v
}

/// One integer parameter, its value the minimal varint of `x`.
pub open spec fn spec_tp_int(id: u64, x: u64) -> Seq<u8> {
    spec_tp_entry(id, spec_varint(x))
}

/// Integer parameters 0x03 through 0x0b, then 0x0c if set, then 0x0e.
pub open spec fn spec_server_tail(p: SpecTp) -> Seq<u8> {
    spec_tp_int(TP_MAX_UDP_PAYLOAD_SIZE, p.max_udp_payload_size) + (spec_tp_int(
        TP_INITIAL_MAX_DATA,
        p.initial_max_data,
    ) + (spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL, p.initial_max_stream_data_bidi_local)
        + (spec_tp_int(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        p.initial_max_stream_data_bidi_remote,
    ) + (spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_UNI, p.initial_max_stream_data_uni) + (
    spec_tp_int(TP_INITIAL_MAX_STREAMS_BIDI, p.initial_max_streams_bidi) + (spec_tp_int(
        TP_INITIAL_MAX_STREAMS_UNI,
        p.initial_max_streams_uni,
    ) + (spec_tp_int(TP_ACK_DELAY_EXPONENT, p.ack_delay_exponent) + (spec_tp_int(
        TP_MAX_ACK_DELAY,
        p.max_ack_delay,
    ) + spec_server_end(p)))))))))
}

/// disable_active_migration if set, then active_connection_id_limit, then retry_source_connection_id if set.
pub open spec fn spec_server_end(p: SpecTp) -> Seq<u8> {
    let rest = spec_tp_int(TP_ACTIVE_CONNECTION_ID_LIMIT, p.active_connection_id_limit) + spec_server_retry(p);
    if p.disable_active_migration {
        spec_tp_entry(TP_DISABLE_ACTIVE_MIGRATION, Seq::empty()) + rest
    } else {
        rest
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# If it sends a Retry packet, a server also includes the
//# Source Connection ID field from the Retry packet in the
//# retry_source_connection_id transport parameter.
/// retry_source_connection_id, on a connection that followed a Retry.
pub open spec fn spec_server_retry(p: SpecTp) -> Seq<u8> {
    match p.retry_source_connection_id {
        Some(c) => spec_tp_entry(TP_RETRY_SOURCE_CONNECTION_ID, c),
        None => Seq::empty(),
    }
}

/// What `serialize_server_params` writes: 0x00, 0x0f, 0x02, 0x01, 0x03-0x0b, 0x0c if set,
/// 0x0e, 0x10 if set, each once and every integer even at its default.
pub open spec fn spec_server_tp_bytes(p: SpecTp) -> Seq<u8> {
    spec_tp_entry(
        TP_ORIGINAL_DESTINATION_CONNECTION_ID,
        p.original_destination_connection_id.unwrap(),
    ) + (spec_tp_entry(TP_INITIAL_SOURCE_CONNECTION_ID, p.initial_source_connection_id.unwrap())
        + (spec_tp_entry(TP_STATELESS_RESET_TOKEN, p.stateless_reset_token.unwrap()) + (
    spec_tp_int(TP_MAX_IDLE_TIMEOUT, p.max_idle_timeout) + spec_server_tail(p))))
}

/// The longest `spec_server_tp_bytes`: three 20-byte CIDs (22 each), the token (18), eleven
/// integers (at most 10 each) and disable_active_migration (2).
pub const MAX_SERVER_TP_LEN: usize = 196;

// =============================================================================
// Proofs
// =============================================================================

/// One parameter at offset `p` is read and applied, and parsing continues after it.
proof fn lemma_tp_step(
    b: Seq<u8>,
    p: int,
    id: u64,
    v: Seq<u8>,
    tail: Seq<u8>,
    from_client: bool,
    t: SpecTp,
    seen: u32,
    unk: Seq<u64>,
)
    requires
        0 <= p <= b.len(),
        id <= VARINT_MAX,
        v.len() <= VARINT_MAX,
        b.skip(p) == spec_tp_entry(id, v) + tail,
    ensures
        p + spec_tp_entry(id, v).len() <= b.len(),
        b.skip(p + spec_tp_entry(id, v).len()) == tail,
        rfc_tp_from(b, p, from_client, t, seen, unk) == match rfc_tp_apply(id, v, from_client, t, seen) {
            None => Err(TRANSPORT_PARAMETER_ERROR),
            Some((t2, seen2)) => rfc_tp_from(
                b,
                p + spec_tp_entry(id, v).len(),
                from_client,
                t2,
                seen2,
                tp_unk_next(id, unk),
            ),
        },
{
    hide(rfc_varint_decode);
    hide(rfc_tp_apply);
    let len = v.len() as u64;
    let n1 = spec_varint(id).len() as int;
    let n2 = spec_varint(len).len() as int;
    assert(b.skip(p) =~= spec_varint(id) + (spec_varint(len) + (v + tail)));
    lemma_varint_at(b, p, id, spec_varint(len) + (v + tail));
    lemma_varint_at(b, p + n1, len, v + tail);
    let r = p + n1 + n2;
    assert(b.skip(r) == v + tail);
    assert(b.subrange(r, r + v.len()) =~= v) by {
        assert forall|i: int| 0 <= i < v.len() implies b.subrange(r, r + v.len())[i] == v[i] by {
            assert(b.skip(r)[i] == b[r + i]);
        }
    }
    assert(b.skip(r + v.len()) =~= tail) by {
        assert forall|i: int| 0 <= i < tail.len() implies b.skip(r + v.len())[i] == tail[i] by {
            assert(b.skip(r)[v.len() + i] == b[r + v.len() + i]);
        }
    }
}

/// The seen-mask after each parameter the server writes, in its order.
proof fn lemma_server_masks()
    ensures
        0u32 & tp_bit(0x00) == 0 && 0u32 | tp_bit(0x00) == 0x0001u32,
        0x0001u32 & tp_bit(0x0f) == 0 && 0x0001u32 | tp_bit(0x0f) == 0x8001u32,
        0x8001u32 & tp_bit(0x02) == 0 && 0x8001u32 | tp_bit(0x02) == 0x8005u32,
        0x8005u32 & tp_bit(0x01) == 0 && 0x8005u32 | tp_bit(0x01) == 0x8007u32,
        0x8007u32 & tp_bit(0x03) == 0 && 0x8007u32 | tp_bit(0x03) == 0x800fu32,
        0x800fu32 & tp_bit(0x04) == 0 && 0x800fu32 | tp_bit(0x04) == 0x801fu32,
        0x801fu32 & tp_bit(0x05) == 0 && 0x801fu32 | tp_bit(0x05) == 0x803fu32,
        0x803fu32 & tp_bit(0x06) == 0 && 0x803fu32 | tp_bit(0x06) == 0x807fu32,
        0x807fu32 & tp_bit(0x07) == 0 && 0x807fu32 | tp_bit(0x07) == 0x80ffu32,
        0x80ffu32 & tp_bit(0x08) == 0 && 0x80ffu32 | tp_bit(0x08) == 0x81ffu32,
        0x81ffu32 & tp_bit(0x09) == 0 && 0x81ffu32 | tp_bit(0x09) == 0x83ffu32,
        0x83ffu32 & tp_bit(0x0a) == 0 && 0x83ffu32 | tp_bit(0x0a) == 0x87ffu32,
        0x87ffu32 & tp_bit(0x0b) == 0 && 0x87ffu32 | tp_bit(0x0b) == 0x8fffu32,
        0x8fffu32 & tp_bit(0x0c) == 0 && 0x8fffu32 | tp_bit(0x0c) == 0x9fffu32,
        0x8fffu32 & tp_bit(0x0e) == 0,
        0x9fffu32 & tp_bit(0x0e) == 0,
        (0x8fffu32 | tp_bit(0x0e)) & tp_bit(0x10) == 0,
        (0x9fffu32 | tp_bit(0x0e)) & tp_bit(0x10) == 0,
{
    assert(0u32 & (1u32 << 0u32) == 0 && 0u32 | (1u32 << 0u32) == 0x0001u32) by (bit_vector);
    assert(0x0001u32 & (1u32 << 15u32) == 0 && 0x0001u32 | (1u32 << 15u32) == 0x8001u32)
        by (bit_vector);
    assert(0x8001u32 & (1u32 << 2u32) == 0 && 0x8001u32 | (1u32 << 2u32) == 0x8005u32)
        by (bit_vector);
    assert(0x8005u32 & (1u32 << 1u32) == 0 && 0x8005u32 | (1u32 << 1u32) == 0x8007u32)
        by (bit_vector);
    assert(0x8007u32 & (1u32 << 3u32) == 0 && 0x8007u32 | (1u32 << 3u32) == 0x800fu32)
        by (bit_vector);
    assert(0x800fu32 & (1u32 << 4u32) == 0 && 0x800fu32 | (1u32 << 4u32) == 0x801fu32)
        by (bit_vector);
    assert(0x801fu32 & (1u32 << 5u32) == 0 && 0x801fu32 | (1u32 << 5u32) == 0x803fu32)
        by (bit_vector);
    assert(0x803fu32 & (1u32 << 6u32) == 0 && 0x803fu32 | (1u32 << 6u32) == 0x807fu32)
        by (bit_vector);
    assert(0x807fu32 & (1u32 << 7u32) == 0 && 0x807fu32 | (1u32 << 7u32) == 0x80ffu32)
        by (bit_vector);
    assert(0x80ffu32 & (1u32 << 8u32) == 0 && 0x80ffu32 | (1u32 << 8u32) == 0x81ffu32)
        by (bit_vector);
    assert(0x81ffu32 & (1u32 << 9u32) == 0 && 0x81ffu32 | (1u32 << 9u32) == 0x83ffu32)
        by (bit_vector);
    assert(0x83ffu32 & (1u32 << 10u32) == 0 && 0x83ffu32 | (1u32 << 10u32) == 0x87ffu32)
        by (bit_vector);
    assert(0x87ffu32 & (1u32 << 11u32) == 0 && 0x87ffu32 | (1u32 << 11u32) == 0x8fffu32)
        by (bit_vector);
    assert(0x8fffu32 & (1u32 << 12u32) == 0 && 0x8fffu32 | (1u32 << 12u32) == 0x9fffu32)
        by (bit_vector);
    assert(0x8fffu32 & (1u32 << 14u32) == 0 && 0x9fffu32 & (1u32 << 14u32) == 0)
        by (bit_vector);
    assert((0x8fffu32 | (1u32 << 14u32)) & (1u32 << 16u32) == 0 && (0x9fffu32 | (1u32 << 14u32)) & (1u32 << 16u32)
        == 0) by (bit_vector);
}

/// One integer parameter the server writes reads back into its field.
proof fn lemma_int_step(
    b: Seq<u8>,
    p: int,
    id: u64,
    x: u64,
    tail: Seq<u8>,
    t: SpecTp,
    seen: u32,
)
    requires
        0 <= p <= b.len(),
        is_int_tp(id),
        x <= VARINT_MAX,
        tp_int_valid(id, x),
        seen & tp_bit(id) == 0,
        b.skip(p) == spec_tp_int(id, x) + tail,
    ensures
        p + spec_tp_int(id, x).len() <= b.len(),
        b.skip(p + spec_tp_int(id, x).len()) == tail,
        rfc_tp_from(b, p, false, t, seen, Seq::empty()) == rfc_tp_from(
            b,
            p + spec_tp_int(id, x).len(),
            false,
            spec_set_int(t, id, x),
            seen | tp_bit(id),
            Seq::empty(),
        ),
{
    theorem_serialize_matches_rfc(x);
    lemma_tp_step(b, p, id, spec_varint(x), tail, false, t, seen, Seq::empty());
}

/// Parsing ends at the end of the bytes.
proof fn lemma_tp_end(b: Seq<u8>, p: int, t: SpecTp, seen: u32)
    requires
        0 <= p <= b.len(),
        b.skip(p) == Seq::<u8>::empty(),
    ensures
        rfc_tp_from(b, p, false, t, seen, Seq::empty()) == Ok::<SpecTp, u64>(t),
{
    assert(b.skip(p).len() == 0);
    lemma_dup_empty();
}

/// `spec_server_retry(s)`, the last parameter if any, read back into `s`.
proof fn lemma_server_retry(b: Seq<u8>, p: int, s: SpecTp, t: SpecTp, seen: u32)
    requires
        0 <= p <= b.len(),
        s.retry_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN,
        b.skip(p) == spec_server_retry(s),
        t == (SpecTp { retry_source_connection_id: None, ..s }),
        seen & tp_bit(TP_RETRY_SOURCE_CONNECTION_ID) == 0,
    ensures
        rfc_tp_from(b, p, false, t, seen, Seq::empty()) == Ok::<SpecTp, u64>(s),
{
    match s.retry_source_connection_id {
        Some(c) => {
            let e = spec_tp_entry(TP_RETRY_SOURCE_CONNECTION_ID, c);
            assert(e + Seq::<u8>::empty() =~= e);
            lemma_tp_step(b, p, TP_RETRY_SOURCE_CONNECTION_ID, c, Seq::empty(), false, t, seen, Seq::empty());
            lemma_tp_end(b, p + e.len(), s, seen | tp_bit(TP_RETRY_SOURCE_CONNECTION_ID));
        },
        None => {
            lemma_tp_end(b, p, t, seen);
            assert(t == s);
        },
    }
}

/// The integers and the end of the server's parameters read back into `s`, from a `t` that
/// already holds the rest of `s`.
proof fn lemma_server_tail(b: Seq<u8>, p: int, s: SpecTp, t: SpecTp)
    requires
        0 <= p <= b.len(),
        server_tp_wf(s),
        b.skip(p) == spec_server_tail(s),
        t.original_destination_connection_id == s.original_destination_connection_id,
        t.initial_source_connection_id == s.initial_source_connection_id,
        t.stateless_reset_token == s.stateless_reset_token,
        t.max_idle_timeout == s.max_idle_timeout,
        !t.disable_active_migration,
        t.retry_source_connection_id is None,
    ensures
        rfc_tp_from(b, p, false, t, 0x8007u32, Seq::empty()) == Ok::<SpecTp, u64>(s),
{
    hide(rfc_tp_from);
    hide(spec_tp_int);
    hide(spec_tp_entry);
    lemma_server_masks();
    let i3 = spec_tp_int(TP_MAX_UDP_PAYLOAD_SIZE, s.max_udp_payload_size);
    let i4 = spec_tp_int(TP_INITIAL_MAX_DATA, s.initial_max_data);
    let i5 = spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL, s.initial_max_stream_data_bidi_local);
    let i6 = spec_tp_int(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        s.initial_max_stream_data_bidi_remote,
    );
    let i7 = spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_UNI, s.initial_max_stream_data_uni);
    let i8 = spec_tp_int(TP_INITIAL_MAX_STREAMS_BIDI, s.initial_max_streams_bidi);
    let i9 = spec_tp_int(TP_INITIAL_MAX_STREAMS_UNI, s.initial_max_streams_uni);
    let i10 = spec_tp_int(TP_ACK_DELAY_EXPONENT, s.ack_delay_exponent);
    let i11 = spec_tp_int(TP_MAX_ACK_DELAY, s.max_ack_delay);
    let end = spec_server_end(s);
    let t3 = spec_set_int(t, TP_MAX_UDP_PAYLOAD_SIZE, s.max_udp_payload_size);
    let t4 = spec_set_int(t3, TP_INITIAL_MAX_DATA, s.initial_max_data);
    let t5 = spec_set_int(
        t4,
        TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL,
        s.initial_max_stream_data_bidi_local,
    );
    let t6 = spec_set_int(
        t5,
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        s.initial_max_stream_data_bidi_remote,
    );
    let t7 = spec_set_int(t6, TP_INITIAL_MAX_STREAM_DATA_UNI, s.initial_max_stream_data_uni);
    let t8 = spec_set_int(t7, TP_INITIAL_MAX_STREAMS_BIDI, s.initial_max_streams_bidi);
    let t9 = spec_set_int(t8, TP_INITIAL_MAX_STREAMS_UNI, s.initial_max_streams_uni);
    let t10 = spec_set_int(t9, TP_ACK_DELAY_EXPONENT, s.ack_delay_exponent);
    let t11 = spec_set_int(t10, TP_MAX_ACK_DELAY, s.max_ack_delay);
    let q4 = p + i3.len();
    let q5 = q4 + i4.len();
    let q6 = q5 + i5.len();
    let q7 = q6 + i6.len();
    let q8 = q7 + i7.len();
    let q9 = q8 + i8.len();
    let q10 = q9 + i9.len();
    let q11 = q10 + i10.len();
    let q12 = q11 + i11.len();
    let r10 = i11 + end;
    let r9 = i10 + r10;
    let r8 = i9 + r9;
    let r7 = i8 + r8;
    let r6 = i7 + r7;
    let r5 = i6 + r6;
    let r4 = i5 + r5;
    let r3 = i4 + r4;
    assert(spec_server_tail(s) == i3 + r3);
    lemma_int_step(b, p, TP_MAX_UDP_PAYLOAD_SIZE, s.max_udp_payload_size, r3, t, 0x8007u32);
    lemma_int_step(b, q4, TP_INITIAL_MAX_DATA, s.initial_max_data, r4, t3, 0x800fu32);
    lemma_int_step(
        b,
        q5,
        TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL,
        s.initial_max_stream_data_bidi_local,
        r5,
        t4,
        0x801fu32,
    );
    lemma_int_step(
        b,
        q6,
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        s.initial_max_stream_data_bidi_remote,
        r6,
        t5,
        0x803fu32,
    );
    lemma_int_step(
        b,
        q7,
        TP_INITIAL_MAX_STREAM_DATA_UNI,
        s.initial_max_stream_data_uni,
        r7,
        t6,
        0x807fu32,
    );
    lemma_int_step(b, q8, TP_INITIAL_MAX_STREAMS_BIDI, s.initial_max_streams_bidi, r8, t7, 0x80ffu32);
    lemma_int_step(b, q9, TP_INITIAL_MAX_STREAMS_UNI, s.initial_max_streams_uni, r9, t8, 0x81ffu32);
    lemma_int_step(b, q10, TP_ACK_DELAY_EXPONENT, s.ack_delay_exponent, r10, t9, 0x83ffu32);
    lemma_int_step(b, q11, TP_MAX_ACK_DELAY, s.max_ack_delay, end, t10, 0x87ffu32);
    let acl = spec_tp_int(TP_ACTIVE_CONNECTION_ID_LIMIT, s.active_connection_id_limit);
    let re = spec_server_retry(s);
    if s.disable_active_migration {
        let dam = spec_tp_entry(TP_DISABLE_ACTIVE_MIGRATION, Seq::empty());
        let t12 = SpecTp { disable_active_migration: true, ..t11 };
        lemma_tp_step(b, q12, TP_DISABLE_ACTIVE_MIGRATION, Seq::empty(), acl + re, false, t11, 0x8fffu32, Seq::empty());
        lemma_int_step(
            b,
            q12 + dam.len(),
            TP_ACTIVE_CONNECTION_ID_LIMIT,
            s.active_connection_id_limit,
            re,
            t12,
            0x9fffu32,
        );
        let t13 = spec_set_int(t12, TP_ACTIVE_CONNECTION_ID_LIMIT, s.active_connection_id_limit);
        assert(t13 == (SpecTp { retry_source_connection_id: None, ..s }));
        lemma_server_retry(b, q12 + dam.len() + acl.len(), s, t13, 0x9fffu32 | tp_bit(TP_ACTIVE_CONNECTION_ID_LIMIT));
    } else {
        lemma_int_step(
            b,
            q12,
            TP_ACTIVE_CONNECTION_ID_LIMIT,
            s.active_connection_id_limit,
            re,
            t11,
            0x8fffu32,
        );
        let t13 = spec_set_int(t11, TP_ACTIVE_CONNECTION_ID_LIMIT, s.active_connection_id_limit);
        assert(t13 == (SpecTp { retry_source_connection_id: None, ..s }));
        lemma_server_retry(b, q12 + acl.len(), s, t13, 0x8fffu32 | tp_bit(TP_ACTIVE_CONNECTION_ID_LIMIT));
    }
}

/// Parsing what `serialize_server_params` wrote, read back with `from_client == false`,
/// recovers the parameters.
pub proof fn theorem_server_tp_roundtrip(p: SpecTp)
    requires
        server_tp_wf(p),
    ensures
        rfc_transport_params(spec_server_tp_bytes(p), false) == Ok::<SpecTp, u64>(p),
{
    hide(rfc_tp_from);
    hide(spec_server_tail);
    lemma_server_masks();
    let b = spec_server_tp_bytes(p);
    let o = p.original_destination_connection_id.unwrap();
    let i = p.initial_source_connection_id.unwrap();
    let k = p.stateless_reset_token.unwrap();
    let eo = spec_tp_entry(TP_ORIGINAL_DESTINATION_CONNECTION_ID, o);
    let ei = spec_tp_entry(TP_INITIAL_SOURCE_CONNECTION_ID, i);
    let ek = spec_tp_entry(TP_STATELESS_RESET_TOKEN, k);
    let e1 = spec_tp_int(TP_MAX_IDLE_TIMEOUT, p.max_idle_timeout);
    let rest = spec_server_tail(p);
    let t0 = spec_default_tp();
    let t1 = SpecTp { original_destination_connection_id: Some(o), ..t0 };
    let t2 = SpecTp { initial_source_connection_id: Some(i), ..t1 };
    let t3 = SpecTp { stateless_reset_token: Some(k), ..t2 };
    let t4 = spec_set_int(t3, TP_MAX_IDLE_TIMEOUT, p.max_idle_timeout);
    lemma_skip0(b);
    lemma_tp_step(b, 0, TP_ORIGINAL_DESTINATION_CONNECTION_ID, o, ei + (ek + (e1 + rest)), false,
        t0, 0u32, Seq::empty());
    lemma_tp_step(b, eo.len() as int, TP_INITIAL_SOURCE_CONNECTION_ID, i, ek + (e1 + rest),
        false, t1, 0x0001u32, Seq::empty());
    lemma_tp_step(b, (eo.len() + ei.len()) as int, TP_STATELESS_RESET_TOKEN, k, e1 + rest,
        false, t2, 0x8001u32, Seq::empty());
    let q = (eo.len() + ei.len() + ek.len()) as int;
    lemma_int_step(b, q, TP_MAX_IDLE_TIMEOUT, p.max_idle_timeout, rest, t3, 0x8005u32);
    lemma_server_tail(b, q + e1.len(), p, t4);
}

// =============================================================================
// A client's parameters, as parsed (3d D7)
// =============================================================================

/// What `rfc_transport_params(_, true)` guarantees of every `Ok`: each integer a varint and
/// within its §18.2 bounds, no server-only parameter, and a CID of at most 20 bytes.
pub open spec fn peer_tp_wf(t: SpecTp) -> bool {
    &&& t.max_idle_timeout <= VARINT_MAX
    &&& t.max_udp_payload_size <= VARINT_MAX
    &&& t.initial_max_data <= VARINT_MAX
    &&& t.initial_max_stream_data_bidi_local <= VARINT_MAX
    &&& t.initial_max_stream_data_bidi_remote <= VARINT_MAX
    &&& t.initial_max_stream_data_uni <= VARINT_MAX
    &&& t.initial_max_streams_bidi <= VARINT_MAX
    &&& t.initial_max_streams_uni <= VARINT_MAX
    &&& t.ack_delay_exponent <= VARINT_MAX
    &&& t.max_ack_delay <= VARINT_MAX
    &&& t.active_connection_id_limit <= VARINT_MAX
    &&& t.max_udp_payload_size >= 1200
    &&& t.ack_delay_exponent <= 20
    &&& t.max_ack_delay < MAX_ACK_DELAY_LIMIT
    &&& t.active_connection_id_limit >= 2
    &&& t.initial_max_streams_bidi <= MAX_STREAMS_LIMIT
    &&& t.initial_max_streams_uni <= MAX_STREAMS_LIMIT
    &&& t.original_destination_connection_id is None
    &&& t.stateless_reset_token is None
    &&& t.retry_source_connection_id is None
    &&& t.initial_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN
}

/// A decoded varint is at most `VARINT_MAX`.
proof fn lemma_decode_le_max(b: Seq<u8>)
    ensures
        rfc_varint_decode(b) matches Some((_, x)) ==> x <= VARINT_MAX,
{
    theorem_matches_rfc(b);
    lemma_parse_bound::<false>(b);
}

/// Setting a valid integer keeps `peer_tp_wf`.
proof fn lemma_set_int_wf(t: SpecTp, id: u64, x: u64)
    requires
        peer_tp_wf(t),
        is_int_tp(id),
        x <= VARINT_MAX,
        tp_int_valid(id, x),
    ensures
        peer_tp_wf(spec_set_int(t, id, x)),
{
}

/// One parameter from a client keeps `peer_tp_wf`.
proof fn lemma_tp_apply_wf(id: u64, v: Seq<u8>, t: SpecTp, seen: u32)
    requires
        peer_tp_wf(t),
    ensures
        rfc_tp_apply(id, v, true, t, seen) matches Some((t2, _)) ==> peer_tp_wf(t2),
{
    lemma_decode_le_max(v);
    if is_int_tp(id) {
        if let Some((_, x)) = rfc_varint_decode(v) {
            if tp_int_valid(id, x) {
                lemma_set_int_wf(t, id, x);
            }
        }
    }
}

/// The parameters from offset `p` on, from a client, keep `peer_tp_wf`.
proof fn lemma_tp_from_wf(b: Seq<u8>, p: int, t: SpecTp, seen: u32, unk: Seq<u64>)
    requires
        peer_tp_wf(t),
    ensures
        rfc_tp_from(b, p, true, t, seen, unk) matches Ok(t2) ==> peer_tp_wf(t2),
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
{
    if p < b.len() {
        lemma_decode_len_bounds(b.skip(p));
        if let Some((id, q)) = rfc_vint(b, p) {
            lemma_decode_len_bounds(b.skip(q));
            if let Some((len, r)) = rfc_vint(b, q) {
                if let Some((v, s)) = rfc_bytes(b, r, len as int) {
                    if let Some((t2, seen2)) = rfc_tp_apply(id, v, true, t, seen) {
                        lemma_tp_apply_wf(id, v, t, seen);
                        lemma_tp_from_wf(b, s, t2, seen2, tp_unk_next(id, unk));
                    }
                }
            }
        }
    }
}

/// Every client transport parameters extension that parses is `peer_tp_wf`, whatever its
/// bytes.
pub proof fn theorem_peer_tp_wf(b: Seq<u8>)
    ensures
        rfc_transport_params(b, true) matches Ok(t) ==> peer_tp_wf(t),
{
    assert(MAX_ACK_DELAY_LIMIT == 0x4000 && MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (bit_vector);
    lemma_tp_from_wf(b, 0, spec_default_tp(), 0, Seq::empty());
}

// =============================================================================
// A client's parameters, as refused (9a T4)
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# Those
//# transport parameters that are identified as integers use a variable-
//# length integer encoding; see Section 16.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18
//# The Transport Parameter Length field contains the length of the
//# Transport Parameter Value field in bytes.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# The default for this parameter is the maximum permitted UDP
//# payload of 65527.  Values below 1200 are invalid.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# Values above 20 are invalid.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# Values of 2^14 or greater are invalid.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# The value of the
//# active_connection_id_limit parameter MUST be at least 2.  An
//# endpoint that receives a value less than 2 MUST close the
//# connection with an error of type TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
//# If a max_streams transport parameter or a MAX_STREAMS frame is
//# received with a value greater than 2^60, this would allow a maximum
//# stream ID that cannot be expressed as a variable-length integer; see
//# Section 16.  If either is received, the connection MUST be closed
//# immediately with a connection error of type TRANSPORT_PARAMETER_ERROR
//# if the offending value was received in a transport parameter or of
//# type FRAME_ENCODING_ERROR if it was received in a frame; see
//# Section 10.2.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
//# Endpoints that receive a version 1 long header with a
//# value larger than 20 MUST drop the packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2
//# Endpoints that receive a version 1 long header
//# with a value larger than 20 MUST drop the packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# An endpoint MUST treat the following as a connection error of type
//# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# *  a mismatch between values received from a peer in these transport
//#    parameters and the value sent in the corresponding Destination or
//#    Source Connection ID fields of Initial packets.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# This parameter is
//# a sequence of 16 bytes.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# This
//# parameter is a zero-length value.
/// Value `v` is invalid for known parameter `id` (§18.2), written from the RFC text, not
/// from `rfc_tp_value`. The integers are 0x01 and 0x03 to 0x0b and 0x0e. A version 1 Initial
/// with a longer connection ID is dropped (§17.2), so the connection's IDs are at most 20
/// bytes, and a longer connection-ID parameter is a §7.3 mismatch. preferred_address (0x0d) is
/// not modelled: it is server-only, and this crate acts only as a server; a client reading
/// of 0x0d must add Figure 22's format and the zero-length connection ID rule.
pub open spec fn tp_value_invalid(id: u64, v: Seq<u8>) -> bool {
    if id == TP_MAX_IDLE_TIMEOUT || id == TP_MAX_UDP_PAYLOAD_SIZE || id == TP_INITIAL_MAX_DATA
        || id == TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL || id
        == TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE || id == TP_INITIAL_MAX_STREAM_DATA_UNI || id
        == TP_INITIAL_MAX_STREAMS_BIDI || id == TP_INITIAL_MAX_STREAMS_UNI || id
        == TP_ACK_DELAY_EXPONENT || id == TP_MAX_ACK_DELAY || id == TP_ACTIVE_CONNECTION_ID_LIMIT {
        match rfc_varint_decode(v) {
            None => true,
            Some((n, x)) => {
                ||| n != v.len()
                ||| id == TP_MAX_UDP_PAYLOAD_SIZE && x < 1200
                ||| id == TP_ACK_DELAY_EXPONENT && x > 20
                ||| id == TP_MAX_ACK_DELAY && x >= 0x4000  // 2^14
                ||| id == TP_ACTIVE_CONNECTION_ID_LIMIT && x < 2
                ||| (id == TP_INITIAL_MAX_STREAMS_BIDI || id == TP_INITIAL_MAX_STREAMS_UNI) && x
                    > 0x1000_0000_0000_0000  // 2^60
            },
        }
    } else {
        ||| (id == TP_ORIGINAL_DESTINATION_CONNECTION_ID || id == TP_INITIAL_SOURCE_CONNECTION_ID
            || id == TP_RETRY_SOURCE_CONNECTION_ID) && v.len() > 20
        ||| id == TP_STATELESS_RESET_TOKEN && v.len() != 16
        ||| id == TP_DISABLE_ACTIVE_MIGRATION && v.len() != 0
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# A client MUST NOT include any server-only transport parameter:
//# original_destination_connection_id, preferred_address,
//# retry_source_connection_id, or stateless_reset_token.  A server MUST
//# treat receipt of any of these transport parameters as a connection
//# error of type TRANSPORT_PARAMETER_ERROR.
/// A parameter only a server may send.
pub open spec fn tp_server_only(id: u64) -> bool {
    id == TP_ORIGINAL_DESTINATION_CONNECTION_ID || id == TP_PREFERRED_ADDRESS || id
        == TP_RETRY_SOURCE_CONNECTION_ID || id == TP_STATELESS_RESET_TOKEN
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# TRANSPORT_PARAMETER_ERROR (0x08):  An endpoint received transport
//# parameters that were badly formatted, included an invalid value,
//# omitted a mandatory transport parameter, included a forbidden
//# transport parameter, or were otherwise in error.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18
//# Each transport parameter is encoded as an (identifier, length, value)
//# tuple, as shown in Figure 21:
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint SHOULD treat receipt of
//# duplicate transport parameters as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
/// From offset `p`, reached by parsing `b[..p]`, whose parameter IDs are `ids`, into `t`
/// with mask `seen`, a client's parameters hold one the RFC lets a server refuse: a
/// parameter that is badly formatted (§18, §20.1), an ID, known or not, already in `ids` (§7.4
/// SHOULD, which we chose), server-only (§18.2), or an invalid value (§7.4). `ids` is the
/// RFC quantity (the IDs earlier in `b`); `t` and `seen` only follow the parse.
pub open spec fn allowed_tp_err_from(b: Seq<u8>, p: int, ids: Set<u64>, t: SpecTp, seen: u32) -> bool
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
    via allowed_tp_err_decreases
{
    if p >= b.len() {
        false
    } else {
        match rfc_vint(b, p) {
            None => true,
            Some((id, q)) => match rfc_vint(b, q) {
                None => true,
                Some((len, r)) => match rfc_bytes(b, r, len as int) {
                    None => true,
                    Some((v, s)) => {
                        ||| ids.contains(id)
                        ||| tp_server_only(id)
                        ||| id <= TP_RETRY_SOURCE_CONNECTION_ID && tp_value_invalid(id, v)
                        ||| match rfc_tp_apply(id, v, true, t, seen) {
                            Some((t2, seen2)) => allowed_tp_err_from(b, s, ids.insert(id), t2, seen2),
                            None => false,
                        }
                    },
                },
            },
        }
    }
}

#[verifier::decreases_by]
proof fn allowed_tp_err_decreases(b: Seq<u8>, p: int, ids: Set<u64>, t: SpecTp, seen: u32) {
    lemma_decode_len_bounds(b.skip(p));
    if let Some((n, _)) = rfc_varint_decode(b.skip(p)) {
        lemma_decode_len_bounds(b.skip(p + n));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# TRANSPORT_PARAMETER_ERROR (0x08):  An endpoint received transport
//# parameters that were badly formatted, included an invalid value,
//# omitted a mandatory transport parameter, included a forbidden
//# transport parameter, or were otherwise in error.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint SHOULD treat receipt of
//# duplicate transport parameters as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# A client MUST NOT include any server-only transport parameter:
//# original_destination_connection_id, preferred_address,
//# retry_source_connection_id, or stateless_reset_token.  A server MUST
//# treat receipt of any of these transport parameters as a connection
//# error of type TRANSPORT_PARAMETER_ERROR.
/// A client's transport parameters extension value holds a parameter the RFC lets a server
/// refuse with TRANSPORT_PARAMETER_ERROR.
pub open spec fn allowed_tp_err(b: Seq<u8>) -> bool {
    allowed_tp_err_from(b, 0, Set::empty(), spec_default_tp(), 0)
}

/// The mask `seen` marks exactly the known IDs in `ids`.
spec fn tp_seen_is(seen: u32, ids: Set<u64>) -> bool {
    forall|i: u64| i <= TP_RETRY_SOURCE_CONNECTION_ID ==> (#[trigger] ids.contains(i) <==> seen
        & tp_bit(i) != 0)
}

/// `unk` lists exactly the unknown IDs in `ids`.
spec fn tp_unk_is(unk: Seq<u64>, ids: Set<u64>) -> bool {
    forall|i: u64| i > TP_RETRY_SOURCE_CONNECTION_ID ==> (#[trigger] ids.contains(i) <==> unk.contains(i))
}

/// The empty list holds no repeat.
pub(crate) proof fn lemma_dup_empty()
    ensures
        !tp_dup(Seq::<u64>::empty()),
{
    reveal(tp_dup);
}

/// A pushed value is held, and makes a repeat exactly when it was held already.
pub(crate) proof fn lemma_dup_push(s: Seq<u64>, x: u64)
    ensures
        tp_dup(s.push(x)) == (tp_dup(s) || s.contains(x)),
        forall|i: u64| #[trigger] s.push(x).contains(i) == (s.contains(i) || i == x),
{
    reveal(tp_dup);
    assert forall|i: u64| #[trigger] s.push(x).contains(i) == (s.contains(i) || i == x) by {
        if s.push(x).contains(i) {
            let k = choose|k: int| 0 <= k < s.push(x).len() && s.push(x)[k] == i;
            if k < s.len() {
                assert(s[k] == i);
            }
        }
        if s.contains(i) {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == i;
            assert(s.push(x)[k] == i);
        }
        if i == x {
            assert(s.push(x)[s.len() as int] == i);
        }
    }
    if tp_dup(s.push(x)) {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < s.push(x).len() && s.push(x)[i] == s.push(x)[j];
        if j < s.len() {
            assert(s[i] == s[j]);
        } else {
            assert(s[i] == x);
        }
    }
    if tp_dup(s) {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < s.len() && s[i] == s[j];
        assert(s.push(x)[i] == s.push(x)[j]);
    }
    if s.contains(x) {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
        assert(s.push(x)[k] == s.push(x)[s.len() as int]);
    }
}

/// The unknown-ID list follows `ids` through one parameter, and a repeat shows as a held ID.
proof fn lemma_tp_unk_step(unk: Seq<u64>, ids: Set<u64>, id: u64)
    ensures
        tp_unk_is(Seq::empty(), Set::empty()),
        tp_unk_is(unk, ids) ==> tp_unk_is(tp_unk_next(id, unk), ids.insert(id)),
        tp_dup(tp_unk_next(id, unk)) == (tp_dup(unk) || (id > TP_RETRY_SOURCE_CONNECTION_ID && unk.contains(id))),
{
    lemma_dup_push(unk, id);
    assert(!Seq::<u64>::empty().contains(0u64));
}

/// Bit `j` of `seen | (1 << a)`, for `a` and `j` at most 16.
proof fn lemma_tp_bit_or(seen: u32, a: u32, j: u32)
    by (bit_vector)
    requires
        a <= 16,
        j <= 16,
    ensures
        ((seen | (1u32 << a)) & (1u32 << j) != 0) == ((seen & (1u32 << j) != 0) || a == j),
        0u32 & (1u32 << j) == 0,
{
}

/// The mask matches the IDs seen: empty at the start, and after each parameter.
proof fn lemma_tp_seen_step(seen: u32, ids: Set<u64>, id: u64)
    ensures
        tp_seen_is(0, Set::empty()),
        tp_seen_is(seen, ids) && id <= TP_RETRY_SOURCE_CONNECTION_ID ==> tp_seen_is(
            seen | tp_bit(id),
            ids.insert(id),
        ),
        tp_seen_is(seen, ids) && id > TP_RETRY_SOURCE_CONNECTION_ID ==> tp_seen_is(
            seen,
            ids.insert(id),
        ),
{
    assert forall|i: u64| i <= TP_RETRY_SOURCE_CONNECTION_ID implies (
    #[trigger] Set::<u64>::empty().contains(i) <==> 0u32 & tp_bit(i) != 0) by {
        lemma_tp_bit_or(0, 0, i as u32);
    }
    if tp_seen_is(seen, ids) && id <= TP_RETRY_SOURCE_CONNECTION_ID {
        assert forall|i: u64| i <= TP_RETRY_SOURCE_CONNECTION_ID implies (#[trigger] ids.insert(
            id,
        ).contains(i) <==> (seen | tp_bit(id)) & tp_bit(i) != 0) by {
            lemma_tp_bit_or(seen, id as u32, i as u32);
            assert(ids.contains(i) <==> seen & tp_bit(i) != 0);
        }
    }
    if tp_seen_is(seen, ids) && id > TP_RETRY_SOURCE_CONNECTION_ID {
        assert forall|i: u64| i <= TP_RETRY_SOURCE_CONNECTION_ID implies (#[trigger] ids.insert(
            id,
        ).contains(i) <==> seen & tp_bit(i) != 0) by {
            assert(ids.contains(i) <==> seen & tp_bit(i) != 0);
        }
    }
}

/// For a parameter a client may send, `rfc_tp_value` refuses exactly the §18.2-invalid values.
proof fn lemma_tp_value_allowed(id: u64, v: Seq<u8>, t: SpecTp)
    requires
        id <= TP_RETRY_SOURCE_CONNECTION_ID,
        !tp_server_only(id),
    ensures
        rfc_tp_value(id, v, t) is None <==> tp_value_invalid(id, v),
{
    assert(MAX_ACK_DELAY_LIMIT == 0x4000 && MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (bit_vector);
}

/// From offset `p`, a client's parameters are refused exactly when `allowed_tp_err_from`
/// holds.
#[verifier::spinoff_prover]
proof fn lemma_tp_err_allowed_from(b: Seq<u8>, p: int, ids: Set<u64>, t: SpecTp, seen: u32, unk: Seq<u64>)
    requires
        tp_seen_is(seen, ids),
        tp_unk_is(unk, ids),
    ensures
        rfc_tp_from(b, p, true, t, seen, unk) is Err <==> (allowed_tp_err_from(b, p, ids, t, seen) || tp_dup(
            unk,
        )),
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
{
    hide(rfc_varint_decode);
    hide(rfc_tp_value);
    hide(tp_value_invalid);
    if p < b.len() {
        lemma_decode_len_bounds(b.skip(p));
        if let Some((id, q)) = rfc_vint(b, p) {
            lemma_decode_len_bounds(b.skip(q));
            if let Some((len, r)) = rfc_vint(b, q) {
                if let Some((v, s)) = rfc_bytes(b, r, len as int) {
                    if id <= TP_RETRY_SOURCE_CONNECTION_ID {
                        assert(ids.contains(id) <==> seen & tp_bit(id) != 0);
                        if !tp_server_only(id) {
                            lemma_tp_value_allowed(id, v, t);
                        }
                    } else {
                        assert(ids.contains(id) <==> unk.contains(id));
                    }
                    if let Some((t2, seen2)) = rfc_tp_apply(id, v, true, t, seen) {
                        lemma_tp_seen_step(seen, ids, id);
                        lemma_tp_unk_step(unk, ids, id);
                        lemma_tp_err_allowed_from(b, s, ids.insert(id), t2, seen2, tp_unk_next(id, unk));
                    }
                }
            }
        }
    }
}

/// A server refuses a client's transport parameters only as RFC 9000 §7.4, §18, §18.2 and
/// §20.1 allow, and refuses every one they hold.
pub proof fn lemma_tp_err_allowed(b: Seq<u8>)
    ensures
        rfc_transport_params(b, true) is Err ==> allowed_tp_err(b),
        allowed_tp_err(b) ==> rfc_transport_params(b, true) is Err,
{
    lemma_tp_seen_step(0, Set::empty(), 0);
    lemma_tp_unk_step(Seq::empty(), Set::empty(), 0);
    lemma_tp_err_allowed_from(b, 0, Set::empty(), spec_default_tp(), 0, Seq::empty());
    lemma_dup_empty();
}

/// `allowed_tp_err` is not vacuous: a block holding only a valid one-byte
/// initial_source_connection_id (§7.3) parses, to that ID, and is not refusable; a repeated
/// unknown ID is refused, and refusable (`lemma_allowed_tp_err_unknown_dup`, called here and not exported: a longer
/// ensures made `quictls::pump_crypto` exceed the 8M ceiling).
pub proof fn lemma_allowed_tp_err_rejects()
    ensures
        rfc_transport_params(seq![0x0fu8, 0x01u8, 0xabu8], true) == Ok::<SpecTp, u64>(
            SpecTp { initial_source_connection_id: Some(seq![0xabu8]), ..spec_default_tp() },
        ),
        !allowed_tp_err(seq![0x0fu8, 0x01u8, 0xabu8]),
{
    lemma_allowed_tp_err_unknown_dup();
    lemma_dup_empty();
    let b = seq![0x0fu8, 0x01u8, 0xabu8];
    assert(0x0fu8 >> 6u8 == 0 && 0x01u8 >> 6u8 == 0 && 1u8 << 0u8 == 1 && 0x0fu8 & 0x3f == 0x0f
        && 0x01u8 & 0x3f == 0x01) by (bit_vector);
    assert(0u32 & (1u32 << 15u32) == 0) by (bit_vector);
    assert(b.skip(0)[0] == 0x0f && b.skip(0).subrange(1, 1).len() == 0);
    assert(rfc_varint_decode(b.skip(0)) == Some((1nat, 0x0fu64)));
    assert(b.skip(1)[0] == 0x01 && b.skip(1).subrange(1, 1).len() == 0);
    assert(rfc_varint_decode(b.skip(1)) == Some((1nat, 0x01u64)));
    assert(rfc_bytes(b, 2, 1) == Some((b.subrange(2, 3), 3int)));
    assert(b.subrange(2, 3) =~= seq![0xabu8]);
    reveal_with_fuel(rfc_tp_from, 2);
    reveal_with_fuel(allowed_tp_err_from, 2);
}

/// The other side of the witness: a block holding the unknown ID 0x1b (a reserved `31 * N + 27`, §18.1) twice, each
/// empty, is refused, and refusable (§7.4).
proof fn lemma_allowed_tp_err_unknown_dup()
    ensures
        rfc_transport_params(seq![0x1bu8, 0x00u8, 0x1bu8, 0x00u8], true) is Err,
        allowed_tp_err(seq![0x1bu8, 0x00u8, 0x1bu8, 0x00u8]),
{
    let b = seq![0x1bu8, 0x00u8, 0x1bu8, 0x00u8];
    assert(0x1bu8 >> 6u8 == 0 && 0x00u8 >> 6u8 == 0 && 1u8 << 0u8 == 1 && 0x1bu8 & 0x3f == 0x1b
        && 0x00u8 & 0x3f == 0x00) by (bit_vector);
    assert(b.skip(0)[0] == 0x1b && b.skip(0).subrange(1, 1).len() == 0);
    assert(rfc_varint_decode(b.skip(0)) == Some((1nat, 0x1bu64)));
    assert(b.skip(1)[0] == 0x00 && b.skip(1).subrange(1, 1).len() == 0);
    assert(rfc_varint_decode(b.skip(1)) == Some((1nat, 0x00u64)));
    assert(b.skip(2)[0] == 0x1b && b.skip(2).subrange(1, 1).len() == 0);
    assert(rfc_varint_decode(b.skip(2)) == Some((1nat, 0x1bu64)));
    assert(b.skip(3)[0] == 0x00 && b.skip(3).subrange(1, 1).len() == 0);
    assert(rfc_varint_decode(b.skip(3)) == Some((1nat, 0x00u64)));
    assert(rfc_bytes(b, 2, 0) == Some((b.subrange(2, 2), 2int)));
    assert(rfc_bytes(b, 4, 0) == Some((b.subrange(4, 4), 4int)));
    reveal_with_fuel(rfc_tp_from, 3);
    let u = seq![0x1bu64, 0x1bu64];
    assert(u[0] == u[1]);
    reveal(tp_dup);
    assert(tp_dup(u));
    assert(Seq::<u64>::empty().push(0x1bu64).push(0x1bu64) =~= u);
    lemma_tp_err_allowed(b);
}

// =============================================================================
// Executable code
// =============================================================================

/// The parameters of a peer that sent none.
pub fn default_transport_params() -> (r: TransportParams)
    ensures
        r@ == spec_default_tp(),
{
    TransportParams {
        original_destination_connection_id: None,
        max_idle_timeout: 0,
        stateless_reset_token: None,
        max_udp_payload_size: 65527,
        initial_max_data: 0,
        initial_max_stream_data_bidi_local: 0,
        initial_max_stream_data_bidi_remote: 0,
        initial_max_stream_data_uni: 0,
        initial_max_streams_bidi: 0,
        initial_max_streams_uni: 0,
        ack_delay_exponent: 3,
        max_ack_delay: 25,
        disable_active_migration: false,
        active_connection_id_limit: 2,
        initial_source_connection_id: None,
        retry_source_connection_id: None,
    }
}

/// `rfc_tp_value`: `t` with known parameter `id` set from `v`.
pub(crate) fn tp_value(id: u64, v: &[u8], t: TransportParams) -> (r: (Option<TransportParams>, Ghost<nat>))
    ensures
        match r.0 {
            Some(t2) => rfc_tp_value(id, v@, t@) == Some(t2@),
            None => rfc_tp_value(id, v@, t@) is None,
        },
        // one varint, or a copy of at most MAX_CID_LEN + 1 or RESET_TOKEN_LEN octets (AEAD-COST)
        r.1@ <= 32,
{
    let mut t = t;
    if id == TP_MAX_IDLE_TIMEOUT || (TP_MAX_UDP_PAYLOAD_SIZE <= id && id <= TP_MAX_ACK_DELAY) || id
        == TP_ACTIVE_CONNECTION_ID_LIMIT {
        let (pv, Ghost(wv)) = parse_varint_w(v);
        let x = match pv {
            Some((n, x)) => if n == v.len() {
                x
            } else {
                return (None, Ghost(wv));
            },
            None => return (None, Ghost(wv)),
        };
        if (id == TP_MAX_UDP_PAYLOAD_SIZE && x < 1200) || (id == TP_ACK_DELAY_EXPONENT && x > 20)
            || (id == TP_MAX_ACK_DELAY && x >= MAX_ACK_DELAY_LIMIT) || (id
            == TP_ACTIVE_CONNECTION_ID_LIMIT && x < 2) || ((id == TP_INITIAL_MAX_STREAMS_BIDI || id
            == TP_INITIAL_MAX_STREAMS_UNI) && x > MAX_STREAMS_LIMIT) {
            return (None, Ghost(wv));
        }
        if id == TP_MAX_IDLE_TIMEOUT {
            t.max_idle_timeout = x;
        } else if id == TP_MAX_UDP_PAYLOAD_SIZE {
            t.max_udp_payload_size = x;
        } else if id == TP_INITIAL_MAX_DATA {
            t.initial_max_data = x;
        } else if id == TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL {
            t.initial_max_stream_data_bidi_local = x;
        } else if id == TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE {
            t.initial_max_stream_data_bidi_remote = x;
        } else if id == TP_INITIAL_MAX_STREAM_DATA_UNI {
            t.initial_max_stream_data_uni = x;
        } else if id == TP_INITIAL_MAX_STREAMS_BIDI {
            t.initial_max_streams_bidi = x;
        } else if id == TP_INITIAL_MAX_STREAMS_UNI {
            t.initial_max_streams_uni = x;
        } else if id == TP_ACK_DELAY_EXPONENT {
            t.ack_delay_exponent = x;
        } else if id == TP_MAX_ACK_DELAY {
            t.max_ack_delay = x;
        } else {
            t.active_connection_id_limit = x;
        }
        return (Some(t), Ghost(wv));
    }
    if id == TP_DISABLE_ACTIVE_MIGRATION {
        if v.len() != 0 {
            return (None, Ghost(0));
        }
        t.disable_active_migration = true;
    } else if id == TP_STATELESS_RESET_TOKEN {
        if v.len() != RESET_TOKEN_LEN {
            return (None, Ghost(0));
        }
        let mut k = [0u8; 16];
        k.copy_from_slice(v);
        t.stateless_reset_token = Some(k);
    } else if id == TP_ORIGINAL_DESTINATION_CONNECTION_ID {
        if v.len() > MAX_CID_LEN {
            return (None, Ghost(0));
        }
        t.original_destination_connection_id = Some(exact_copy(v));
    } else if id == TP_INITIAL_SOURCE_CONNECTION_ID {
        if v.len() > MAX_CID_LEN {
            return (None, Ghost(0));
        }
        t.initial_source_connection_id = Some(exact_copy(v));
    } else if id == TP_RETRY_SOURCE_CONNECTION_ID {
        if v.len() > MAX_CID_LEN {
            return (None, Ghost(0));
        }
        t.retry_source_connection_id = Some(exact_copy(v));
    } else {
        return (None, Ghost(0));
    }
    // the token's 16 octets, or a connection ID's copy (its n + 1, AEAD-R2)
    (Some(t), Ghost(MAX_CID_LEN as nat + 1))
}

/// `rfc_tp_apply`: one parameter applied to `t`, with the new seen-mask.
pub(crate) fn tp_apply(id: u64, v: &[u8], from_client: bool, t: TransportParams, seen: u32) -> (r: (Option<
    (TransportParams, u32),
>, Ghost<nat>))
    ensures
        r.1@ <= 32,
        match r.0 {
            Some((t2, seen2)) => rfc_tp_apply(id, v@, from_client, t@, seen) == Some(
                (t2@, seen2),
            ),
            None => rfc_tp_apply(id, v@, from_client, t@, seen) is None,
        },
{
    if id > TP_RETRY_SOURCE_CONNECTION_ID {
        return (Some((t, seen)), Ghost(0));
    }
    let bit = 1u32 << (id as u32);
    if seen & bit != 0 {
        return (None, Ghost(0));
    }
    if id == TP_PREFERRED_ADDRESS || (from_client && (id == TP_RETRY_SOURCE_CONNECTION_ID || id
        == TP_ORIGINAL_DESTINATION_CONNECTION_ID || id == TP_STATELESS_RESET_TOKEN)) {
        return (None, Ghost(0));
    }
    let (r, w) = tp_value(id, v, t);
    match r {
        Some(t2) => (Some((t2, seen | bit)), w),
        None => (None, w),
    }
}

/// `parse_transport_params`' cost on `n` bytes: a parameter (2 bytes at least) its two varints, its value and its push,
/// the unknown IDs' slots made and dropped, and the search for a repeated one.
pub open spec fn c_tp_whole(n: nat) -> nat {
    26 * n + 60 + c_dup(n / 2)
}

/// A peer's transport parameters extension value, parsed whole (a connection parses it as it arrives: `tp_exec`); a server passes `from_client = true`.
pub fn parse_transport_params(b: &[u8], from_client: bool) -> (r: (Result<TransportParams, u64>, Ghost<nat>))
    ensures
        match r.0 {
            Ok(t) => rfc_transport_params(b@, from_client) == Ok::<SpecTp, u64>(t@),
            Err(e) => rfc_transport_params(b@, from_client) == Err::<SpecTp, u64>(e),
        },
        // Rule 5: a server (`from_client`) refuses only what RFC 9000 §7.4, §18, §18.2 and §20.1 allow, and all of it.
        r.0 is Err ==> r.0 == Err::<TransportParams, u64>(TRANSPORT_PARAMETER_ERROR),
        r.0 is Err && from_client ==> allowed_tp_err(b@),
        from_client && allowed_tp_err(b@) ==> r.0 is Err,
        r.1@ <= c_tp_whole(b@.len()),
{
    hide(rfc_varint_decode);
    hide(rfc_tp_apply);
    proof {
        lemma_tp_err_allowed(b@);
    }
    let mut t = default_transport_params();
    let mut seen: u32 = 0;
    // every parameter takes two bytes at least, so this holds the unknown IDs and no push passes it
    let mut unk: CapVec<u64> = CapVec::new(b.len() / 2);
    let ghost hf = b@.len() / 2;
    let ghost mut work: nat = hf + 1;
    let mut p: usize = 0;
    while p < b.len()
        invariant
            p <= b.len(),
            // Rule 5 (`lemma_tp_err_allowed`).
            from_client ==> (rfc_transport_params(b@, true) is Err <==> allowed_tp_err(b@)),
            unk.wf(),
            unk.cap() == b.len() / 2,
            2 * unk@.len() <= p,
            hf == b@.len() / 2,
            work <= hf + 1 + 25 * p,
            rfc_transport_params(b@, from_client) == rfc_tp_from(
                b@,
                p as int,
                from_client,
                t@,
                seen,
                unk@,
            ),
        decreases b.len() - p,
    {
        let (x, Ghost(w1)) = varint_at(b, p);
        let (n1, id) = match x {
            Some(x) => x,
            // `unk` drops on every error: its slots and its free
            None => return (Err(TRANSPORT_PARAMETER_ERROR), Ghost(work + w1 + hf + 1)),
        };
        let q = p + n1;
        let (x, Ghost(w2)) = varint_at(b, q);
        proof {
            // the two varints and the push
            work = work + w1 + w2 + 1;
        }
        let (n2, len) = match x {
            Some(x) => x,
            None => return (Err(TRANSPORT_PARAMETER_ERROR), Ghost(work + hf + 1)),
        };
        let r = q + n2;
        if len > (b.len() - r) as u64 {
            return (Err(TRANSPORT_PARAMETER_ERROR), Ghost(work + hf + 1));
        }
        let s = r + len as usize;
        let v = slice_subrange(b, r, s);
        let (x, Ghost(wa)) = tp_apply(id, v, from_client, t, seen);
        proof {
            work = work + wa;
        }
        match x {
            Some((t2, seen2)) => {
                t = t2;
                seen = seen2;
            },
            None => return (Err(TRANSPORT_PARAMETER_ERROR), Ghost(work + hf + 1)),
        }
        if id > TP_RETRY_SOURCE_CONNECTION_ID {
            unk.push(id);
        }
        p = s;
    }
    // a repeated unknown ID (§7.4): one sort and a pass over its neighbours
    proof {
        reveal(tp_dup);
    }
    let (dup, Ghost(wd)) = ids_have_dup(unk.as_slice());
    proof {
        assert(c_dup(unk@.len()) <= c_dup(hf)) by {
            let (p, q) = (unk@.len(), hf);
            lemma_clog2_mono(p, q);
            assert(p * (clog2(p) + 1) <= q * (clog2(q) + 1)) by (nonlinear_arith)
                requires
                    p <= q,
                    clog2(p) <= clog2(q),
            ;
            let (x, y) = (p * (clog2(p) + 1), q * (clog2(q) + 1));
            assert(c_sort() * (x + 1) <= c_sort() * (y + 1)) by (nonlinear_arith)
                requires
                    x <= y,
            ;
        }
        work = work + wd + hf + 1;
    }
    if dup {
        return (Err(TRANSPORT_PARAMETER_ERROR), Ghost(work));
    }
    (Ok(t), Ghost(work))
}

/// Writes one parameter: ID, Length, Value. `rest` names what the caller writes after it.
fn put_tp_entry(id: u64, v: &[u8], out: &mut Vec<u8>, Ghost(rest): Ghost<Seq<u8>>)
    requires
        id <= 63,
        v.len() <= 63,
    ensures
        final(out)@ + rest == old(out)@ + (spec_tp_entry(id, v@) + rest),
        spec_tp_entry(id, v@).len() == 2 + v.len(),
{
    proof {
        lemma_serialize_bytes::<true>(id);
        lemma_serialize_bytes::<true>(v.len() as u64);
    }
    put_varint(id, out);
    put_varint(v.len() as u64, out);
    put_slice(v, out);
    proof {
        assert(final(out)@ + rest =~= old(out)@ + (spec_tp_entry(id, v@) + rest));
    }
}

/// Writes one integer parameter, its value the minimal varint of `x`.
fn put_tp_int(id: u64, x: u64, out: &mut Vec<u8>, Ghost(rest): Ghost<Seq<u8>>)
    requires
        id <= 63,
        x <= VARINT_MAX,
    ensures
        final(out)@ + rest == old(out)@ + (spec_tp_int(id, x) + rest),
        spec_tp_int(id, x).len() <= 10,
{
    let n = varint_len(x);
    proof {
        theorem_serialize_matches_rfc(x);
        lemma_serialize_bytes::<true>(id);
        lemma_serialize_bytes::<true>(n as u64);
    }
    put_varint(id, out);
    put_varint(n as u64, out);
    put_varint(x, out);
    proof {
        assert(final(out)@ + rest =~= old(out)@ + (spec_tp_int(id, x) + rest));
    }
}

/// Writes `spec_server_end`.
fn put_server_end(p: &TransportParams, out: &mut Vec<u8>)
    requires
        p.active_connection_id_limit <= VARINT_MAX,
        p@.retry_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN,
    ensures
        final(out)@ == old(out)@ + spec_server_end(p@),
        spec_server_end(p@).len() <= 34,
{
    let ghost e = Seq::<u8>::empty();
    let ghost acl = spec_tp_int(TP_ACTIVE_CONNECTION_ID_LIMIT, p.active_connection_id_limit);
    let ghost re = spec_server_retry(p@);
    proof {
        assert(re + e =~= re);
        assert(old(out)@ + (acl + re) =~= old(out)@ + acl + re);
    }
    if p.disable_active_migration {
        put_tp_entry(TP_DISABLE_ACTIVE_MIGRATION, &[], out, Ghost(acl + re));
    }
    let ghost mid = out@;
    put_tp_int(TP_ACTIVE_CONNECTION_ID_LIMIT, p.active_connection_id_limit, out, Ghost(re));
    let ghost last = out@;
    match &p.retry_source_connection_id {
        Some(c) => put_tp_entry(TP_RETRY_SOURCE_CONNECTION_ID, c.as_slice(), out, Ghost(e)),
        None => {},
    }
    proof {
        assert(last + re == mid + (acl + re));
        assert(out@ + e =~= out@);
        assert(last + (re + e) == last + re);
        assert(last + e =~= last);
    }
}

/// Writes `spec_server_tail`.
fn put_server_tail(p: &TransportParams, out: &mut Vec<u8>)
    requires
        server_tp_wf(p@),
    ensures
        final(out)@ == old(out)@ + spec_server_tail(p@),
        spec_server_tail(p@).len() <= 124,
{
    let ghost s = p@;
    let ghost i4 = spec_tp_int(TP_INITIAL_MAX_DATA, s.initial_max_data);
    let ghost i5 = spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL, s.initial_max_stream_data_bidi_local);
    let ghost i6 = spec_tp_int(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        s.initial_max_stream_data_bidi_remote,
    );
    let ghost i7 = spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_UNI, s.initial_max_stream_data_uni);
    let ghost i8 = spec_tp_int(TP_INITIAL_MAX_STREAMS_BIDI, s.initial_max_streams_bidi);
    let ghost i9 = spec_tp_int(TP_INITIAL_MAX_STREAMS_UNI, s.initial_max_streams_uni);
    let ghost i10 = spec_tp_int(TP_ACK_DELAY_EXPONENT, s.ack_delay_exponent);
    let ghost i11 = spec_tp_int(TP_MAX_ACK_DELAY, s.max_ack_delay);
    let ghost end = spec_server_end(s);
    let ghost r10 = i11 + end;
    let ghost r9 = i10 + r10;
    let ghost r8 = i9 + r9;
    let ghost r7 = i8 + r8;
    let ghost r6 = i7 + r7;
    let ghost r5 = i6 + r6;
    let ghost r4 = i5 + r5;
    let ghost r3 = i4 + r4;
    put_tp_int(TP_MAX_UDP_PAYLOAD_SIZE, p.max_udp_payload_size, out, Ghost(r3));
    put_tp_int(TP_INITIAL_MAX_DATA, p.initial_max_data, out, Ghost(r4));
    put_tp_int(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL,
        p.initial_max_stream_data_bidi_local,
        out,
        Ghost(r5),
    );
    put_tp_int(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        p.initial_max_stream_data_bidi_remote,
        out,
        Ghost(r6),
    );
    put_tp_int(TP_INITIAL_MAX_STREAM_DATA_UNI, p.initial_max_stream_data_uni, out, Ghost(r7));
    put_tp_int(TP_INITIAL_MAX_STREAMS_BIDI, p.initial_max_streams_bidi, out, Ghost(r8));
    put_tp_int(TP_INITIAL_MAX_STREAMS_UNI, p.initial_max_streams_uni, out, Ghost(r9));
    put_tp_int(TP_ACK_DELAY_EXPONENT, p.ack_delay_exponent, out, Ghost(r10));
    put_tp_int(TP_MAX_ACK_DELAY, p.max_ack_delay, out, Ghost(end));
    put_server_end(p, out);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST NOT send a parameter more than once in a given
//# transport parameters extension.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-18.2
//# The value of the
//# active_connection_id_limit parameter MUST be at least 2.
/// Writes the server's transport parameters: each ID once, in a fixed order, every integer
/// even at its default. At most `MAX_SERVER_TP_LEN` bytes.
pub fn serialize_server_params(p: &TransportParams, out: &mut Vec<u8>)
    requires
        server_tp_wf(p@),
    ensures
        final(out)@ == old(out)@ + spec_server_tp_bytes(p@),
        final(out)@.len() <= old(out)@.len() + MAX_SERVER_TP_LEN,
{
    let ghost s = p@;
    let ghost ei = spec_tp_entry(TP_INITIAL_SOURCE_CONNECTION_ID, s.initial_source_connection_id.unwrap());
    let ghost ek = spec_tp_entry(TP_STATELESS_RESET_TOKEN, s.stateless_reset_token.unwrap());
    let ghost e1 = spec_tp_int(TP_MAX_IDLE_TIMEOUT, s.max_idle_timeout);
    let ghost tail = spec_server_tail(s);
    match &p.original_destination_connection_id {
        Some(c) => put_tp_entry(
            TP_ORIGINAL_DESTINATION_CONNECTION_ID,
            c.as_slice(),
            out,
            Ghost(ei + (ek + (e1 + tail))),
        ),
        None => {},
    }
    match &p.initial_source_connection_id {
        Some(c) => put_tp_entry(
            TP_INITIAL_SOURCE_CONNECTION_ID,
            c.as_slice(),
            out,
            Ghost(ek + (e1 + tail)),
        ),
        None => {},
    }
    match &p.stateless_reset_token {
        Some(k) => put_tp_entry(TP_STATELESS_RESET_TOKEN, k.as_slice(), out, Ghost(e1 + tail)),
        None => {},
    }
    put_tp_int(TP_MAX_IDLE_TIMEOUT, p.max_idle_timeout, out, Ghost(tail));
    put_server_tail(p, out);
}

// =============================================================================
// Writers into exact buffers (rule 7): the same bytes through a `CapVec` made at its final length, one tick per byte
// (`put_varint_c` charges its length, `push_slice_b` one per byte).
// =============================================================================

/// The ticks `serialize_server_params_c` takes at most: three entries (36 + 36 + 32), one integer (24), and the tail
/// (nine integers, 216, and `put_server_end_c`'s 76).
pub open spec fn x_tp_ser() -> nat {
    420
}

/// `put_tp_entry` into `out`'s free slots: two varint headers (8 each at most) and a tick per value byte.
fn put_tp_entry_c(
    id: u64,
    v: &[u8],
    out: &mut CapVec<u8>,
    Ghost(rest): Ghost<Seq<u8>>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        id <= 63,
        v.len() <= 63,
        old(out).wf(),
        old(out)@.len() + 2 + v.len() <= old(out).cap(),
        old(bud).n() >= 16 + v.len(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ + rest == old(out)@ + (spec_tp_entry(id, v@) + rest),
        spec_tp_entry(id, v@).len() == 2 + v.len(),
        final(out)@.len() == old(out)@.len() + 2 + v.len(),
        old(bud).n() - final(bud).n() <= 16 + v.len(),
{
    proof {
        lemma_serialize_bytes::<true>(id);
        lemma_serialize_bytes::<true>(v.len() as u64);
    }
    put_varint_c(id, out, Tracked(bud));
    put_varint_c(v.len() as u64, out, Tracked(bud));
    let ghost w = out@;
    let ghost n0 = bud.n();
    let _ = out.push_slice_b(v, Tracked(bud));
    proof {
        assert(final(out)@ + rest =~= old(out)@ + (spec_tp_entry(id, v@) + rest));
        assert(spec_tp_entry(id, v@).len() == 2 + v.len());
        assert((final(out)@ + rest).len() == (old(out)@ + (spec_tp_entry(id, v@) + rest)).len());
    }
}

/// `put_tp_int` into `out`'s free slots: three varints, 24 ticks at most.
fn put_tp_int_c(
    id: u64,
    x: u64,
    out: &mut CapVec<u8>,
    Ghost(rest): Ghost<Seq<u8>>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        id <= 63,
        x <= VARINT_MAX,
        old(out).wf(),
        old(out)@.len() + 10 <= old(out).cap(),
        old(bud).n() >= 24,
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ + rest == old(out)@ + (spec_tp_int(id, x) + rest),
        spec_tp_int(id, x).len() <= 10,
        final(out)@.len() <= old(out)@.len() + 10,
        old(bud).n() - final(bud).n() <= 24,
{
    let n = varint_len(x);
    proof {
        theorem_serialize_matches_rfc(x);
        lemma_serialize_bytes::<true>(id);
        lemma_serialize_bytes::<true>(n as u64);
    }
    put_varint_c(id, out, Tracked(bud));
    put_varint_c(n as u64, out, Tracked(bud));
    put_varint_c(x, out, Tracked(bud));
    proof {
        assert(final(out)@ + rest =~= old(out)@ + (spec_tp_int(id, x) + rest));
        assert((final(out)@ + rest).len() == (old(out)@ + (spec_tp_int(id, x) + rest)).len());
    }
}

/// `put_server_end` into `out`'s free slots.
fn put_server_end_c(p: &TransportParams, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        p.active_connection_id_limit <= VARINT_MAX,
        p@.retry_source_connection_id matches Some(c) ==> c.len() <= MAX_CID_LEN,
        old(out).wf(),
        old(out)@.len() + 34 <= old(out).cap(),
        old(bud).n() >= 76,
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_server_end(p@),
        spec_server_end(p@).len() <= 34,
        final(out)@.len() <= old(out)@.len() + 34,
        old(bud).n() - final(bud).n() <= 76,
{
    let ghost e = Seq::<u8>::empty();
    let ghost acl = spec_tp_int(TP_ACTIVE_CONNECTION_ID_LIMIT, p.active_connection_id_limit);
    let ghost re = spec_server_retry(p@);
    proof {
        assert(re + e =~= re);
        assert(old(out)@ + (acl + re) =~= old(out)@ + acl + re);
    }
    if p.disable_active_migration {
        put_tp_entry_c(TP_DISABLE_ACTIVE_MIGRATION, &[], out, Ghost(acl + re), Tracked(bud));
    }
    let ghost mid = out@;
    put_tp_int_c(TP_ACTIVE_CONNECTION_ID_LIMIT, p.active_connection_id_limit, out, Ghost(re), Tracked(bud));
    let ghost last = out@;
    match &p.retry_source_connection_id {
        Some(c) => put_tp_entry_c(TP_RETRY_SOURCE_CONNECTION_ID, c.as_slice(), out, Ghost(e), Tracked(bud)),
        None => {},
    }
    proof {
        assert(last + re == mid + (acl + re));
        assert(out@ + e =~= out@);
        assert(last + (re + e) == last + re);
        assert(last + e =~= last);
    }
}

/// `put_server_tail` into `out`'s free slots: nine integers and the end.
fn put_server_tail_c(p: &TransportParams, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        server_tp_wf(p@),
        old(out).wf(),
        old(out)@.len() + 124 <= old(out).cap(),
        old(bud).n() >= 292,
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_server_tail(p@),
        spec_server_tail(p@).len() <= 124,
        final(out)@.len() <= old(out)@.len() + 124,
        old(bud).n() - final(bud).n() <= 292,
{
    let ghost s = p@;
    let ghost i4 = spec_tp_int(TP_INITIAL_MAX_DATA, s.initial_max_data);
    let ghost i5 = spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL, s.initial_max_stream_data_bidi_local);
    let ghost i6 = spec_tp_int(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        s.initial_max_stream_data_bidi_remote,
    );
    let ghost i7 = spec_tp_int(TP_INITIAL_MAX_STREAM_DATA_UNI, s.initial_max_stream_data_uni);
    let ghost i8 = spec_tp_int(TP_INITIAL_MAX_STREAMS_BIDI, s.initial_max_streams_bidi);
    let ghost i9 = spec_tp_int(TP_INITIAL_MAX_STREAMS_UNI, s.initial_max_streams_uni);
    let ghost i10 = spec_tp_int(TP_ACK_DELAY_EXPONENT, s.ack_delay_exponent);
    let ghost i11 = spec_tp_int(TP_MAX_ACK_DELAY, s.max_ack_delay);
    let ghost end = spec_server_end(s);
    let ghost r10 = i11 + end;
    let ghost r9 = i10 + r10;
    let ghost r8 = i9 + r9;
    let ghost r7 = i8 + r8;
    let ghost r6 = i7 + r7;
    let ghost r5 = i6 + r6;
    let ghost r4 = i5 + r5;
    let ghost r3 = i4 + r4;
    let ghost l0 = old(out)@.len();
    put_tp_int_c(TP_MAX_UDP_PAYLOAD_SIZE, p.max_udp_payload_size, out, Ghost(r3), Tracked(bud));
    put_tp_int_c(TP_INITIAL_MAX_DATA, p.initial_max_data, out, Ghost(r4), Tracked(bud));
    put_tp_int_c(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL,
        p.initial_max_stream_data_bidi_local,
        out,
        Ghost(r5),
        Tracked(bud),
    );
    put_tp_int_c(
        TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
        p.initial_max_stream_data_bidi_remote,
        out,
        Ghost(r6),
        Tracked(bud),
    );
    put_tp_int_c(
        TP_INITIAL_MAX_STREAM_DATA_UNI,
        p.initial_max_stream_data_uni,
        out,
        Ghost(r7),
        Tracked(bud),
    );
    put_tp_int_c(TP_INITIAL_MAX_STREAMS_BIDI, p.initial_max_streams_bidi, out, Ghost(r8), Tracked(bud));
    put_tp_int_c(TP_INITIAL_MAX_STREAMS_UNI, p.initial_max_streams_uni, out, Ghost(r9), Tracked(bud));
    put_tp_int_c(TP_ACK_DELAY_EXPONENT, p.ack_delay_exponent, out, Ghost(r10), Tracked(bud));
    put_tp_int_c(TP_MAX_ACK_DELAY, p.max_ack_delay, out, Ghost(end), Tracked(bud));
    put_server_end_c(p, out, Tracked(bud));
}

/// `serialize_server_params` into the exact buffer `out` (room for `MAX_SERVER_TP_LEN` more bytes), at most `x_tp_ser()`
/// ticks.
pub fn serialize_server_params_c(p: &TransportParams, out: &mut CapVec<u8>, Tracked(bud): Tracked<&mut Budget>)
    requires
        server_tp_wf(p@),
        old(out).wf(),
        old(out)@.len() + MAX_SERVER_TP_LEN <= old(out).cap(),
        old(bud).n() >= x_tp_ser(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_server_tp_bytes(p@),
        // What is written parses back to `p`.
        rfc_transport_params(spec_server_tp_bytes(p@), false) == Ok::<SpecTp, u64>(p@),
        old(bud).n() - final(bud).n() <= x_tp_ser(),
{
    proof {
        theorem_server_tp_roundtrip(p@);
    }
    let ghost s = p@;
    let ghost ei = spec_tp_entry(TP_INITIAL_SOURCE_CONNECTION_ID, s.initial_source_connection_id.unwrap());
    let ghost ek = spec_tp_entry(TP_STATELESS_RESET_TOKEN, s.stateless_reset_token.unwrap());
    let ghost e1 = spec_tp_int(TP_MAX_IDLE_TIMEOUT, s.max_idle_timeout);
    let ghost tail = spec_server_tail(s);
    match &p.original_destination_connection_id {
        Some(c) => put_tp_entry_c(
            TP_ORIGINAL_DESTINATION_CONNECTION_ID,
            c.as_slice(),
            out,
            Ghost(ei + (ek + (e1 + tail))),
            Tracked(bud),
        ),
        None => {},
    }
    match &p.initial_source_connection_id {
        Some(c) => put_tp_entry_c(
            TP_INITIAL_SOURCE_CONNECTION_ID,
            c.as_slice(),
            out,
            Ghost(ek + (e1 + tail)),
            Tracked(bud),
        ),
        None => {},
    }
    match &p.stateless_reset_token {
        Some(k) => put_tp_entry_c(
            TP_STATELESS_RESET_TOKEN,
            k.as_slice(),
            out,
            Ghost(e1 + tail),
            Tracked(bud),
        ),
        None => {},
    }
    put_tp_int_c(TP_MAX_IDLE_TIMEOUT, p.max_idle_timeout, out, Ghost(tail), Tracked(bud));
    put_server_tail_c(p, out, Tracked(bud));
}

} // verus!

/// Test builds only; never prints the reset token.
#[cfg(feature = "test-support")]
impl core::fmt::Debug for TransportParams {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TransportParams")
            .field("original_destination_connection_id", &self.original_destination_connection_id)
            .field("max_idle_timeout", &self.max_idle_timeout)
            .field("stateless_reset_token", &self.stateless_reset_token.is_some().then_some("redacted"))
            .field("max_udp_payload_size", &self.max_udp_payload_size)
            .field("initial_max_data", &self.initial_max_data)
            .field("initial_max_stream_data_bidi_local", &self.initial_max_stream_data_bidi_local)
            .field("initial_max_stream_data_bidi_remote", &self.initial_max_stream_data_bidi_remote)
            .field("initial_max_stream_data_uni", &self.initial_max_stream_data_uni)
            .field("initial_max_streams_bidi", &self.initial_max_streams_bidi)
            .field("initial_max_streams_uni", &self.initial_max_streams_uni)
            .field("ack_delay_exponent", &self.ack_delay_exponent)
            .field("max_ack_delay", &self.max_ack_delay)
            .field("disable_active_migration", &self.disable_active_migration)
            .field("active_connection_id_limit", &self.active_connection_id_limit)
            .field("initial_source_connection_id", &self.initial_source_connection_id)
            .finish()
    }
}
