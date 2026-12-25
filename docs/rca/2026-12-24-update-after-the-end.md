# A key update begun by a connection that was over (cl-tlsens3, 2026-12-24)

- **Defect**: `transmit` began a due key update whatever the connection's phase. A packet that ends the connection has its earlier frames applied first, so an ACK in it moved the largest number
  acknowledged, and the closing connection could update on that ACK alone. RFC 9001 §6.1: "An endpoint MUST NOT initiate a subsequent key update unless it has received an acknowledgment for a packet that
  was sent protected with keys from the current key phase", and the client's packet that breaks the protocol is refused, not received. A peer that follows the RFC cannot tell the difference;
  the statement over the lives could not be made.
- **Escape**: `qs_initiate` read `qs_may` off the connection's fields, and nothing said which packet the number acknowledged came in. Found writing B4 of the master statement.
- **Class**: C12, the other way round: a permission of an open connection left standing after its end.
- **Fix**: `qs_initiate` asks for an open connection. One that is over and out of its confidentiality limit stops sealing (§6.6: "MUST stop using the connection").
- **Catch**: `qs_initiate` is what `transmit_step` ensures, so the old `transmit` no longer verifies.
- **Evidence**: with the spec changed and the code not, `scripts/dev.sh quictls/qsg::ops` fails at `initiate_kp`.
- **Sweep**: the other things `transmit` does beside sending are `aead_close` (Open only already) and the keys' sync (any phase, on purpose: discarding is owed until the end).
