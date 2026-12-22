//! RFC quantities over the wire trace (docs/design/rfcq-verus.md, C8): what the RFCs' connection-error rules read, as spec
//! fns of what this endpoint sent and received. `wire` depends on no protocol crate, so nothing here can name a
//! connection's own state (a counter, a mask, a view): a rule written here reads the trace or does not compile.
use vstd::prelude::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# Packet numbers are divided into three spaces in QUIC:
/// A packet number space.
pub enum RfcSpace {
    Initial,
    Handshake,
    Application,
}

/// A packet this endpoint sent: its space and its packet number.
pub struct RfcSent {
    pub space: RfcSpace,
    pub pn: u64,
}

/// The wire trace: every packet this endpoint has sent on the connection, in order. A quantity of what the peer sent
/// joins here as its own field when a rule needs it.
pub struct RfcTrace {
    pub sent: Seq<RfcSent>,
}

/// The endpoint sent packet `pn` of space `s`.
pub open spec fn rfc_was_sent(t: RfcTrace, s: RfcSpace, pn: u64) -> bool {
    t.sent.contains(RfcSent { space: s, pn })
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# PROTOCOL_VIOLATION (0x0a):  An endpoint detected an error with
//# protocol compliance that was not covered by more specific error
//# codes.
pub spec const RFC_PROTOCOL_VIOLATION: u64 = 0x0a;

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
//# did not send as a connection error of type PROTOCOL_VIOLATION, if it
//# is able to detect the condition.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3
//# Largest Acknowledged:  A variable-length integer representing the
//# largest packet number the peer is acknowledging;
/// An ACK frame of space `s` whose Largest Acknowledged field is `largest` may be refused with `code`: it acknowledges
/// `largest`, a packet the endpoint did not send.
pub open spec fn rfc_ack_refused(t: RfcTrace, s: RfcSpace, largest: u64, code: u64) -> bool {
    &&& code == RFC_PROTOCOL_VIOLATION
    &&& !rfc_was_sent(t, s, largest)
}

/// Non-vacuity: with packet 0 of the Initial space sent, its acknowledgment is refused with no code; one of packet 1, or
/// of packet 0 in another space, may be refused, and with PROTOCOL_VIOLATION only.
pub proof fn lemma_rfc_ack_refused_rejects(code: u64)
    ensures
        ({
            let t = RfcTrace { sent: seq![RfcSent { space: RfcSpace::Initial, pn: 0 }] };
            &&& !rfc_ack_refused(t, RfcSpace::Initial, 0, code)
            &&& rfc_ack_refused(t, RfcSpace::Initial, 1, code) == (code == 0x0a)
            &&& rfc_ack_refused(t, RfcSpace::Handshake, 0, code) == (code == 0x0a)
        }),
{
    let t = RfcTrace { sent: seq![RfcSent { space: RfcSpace::Initial, pn: 0 }] };
    assert(t.sent[0] == RfcSent { space: RfcSpace::Initial, pn: 0 });
}

} // verus!
