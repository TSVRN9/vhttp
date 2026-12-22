# A conforming peer's second key update closed the connection (dq-kp-dropped-trigger, 2026-12-22)

- **Defect**: RFC 9001 §6.2 lets an endpoint close with KEY_UPDATE_ERROR when the peer updates twice "without awaiting
  confirmation". The key phase held the number of the packet that began the peer's update (`unacked_update`) and cleared it only
  when a packet we sent acknowledged that number. The key phase steps when the packet opens, before the connection's gate: a
  packet the gate drops is never acknowledged, and neither is one whose range has left the ACK. The flag then stood for the rest of
  the phase, and the peer's next update, permitted by §6.1, closed the connection.
- **Escape**: the proofs held, of the wrong statement. `kp_tx_step` transcribed §6.2's words ("an acknowledgment for the
  packet that initiated the key update"), and `allowed_key_update_err` took the flag as that quantity. What the peer goes by is
  §6.1: "an acknowledgment for a packet that was sent protected with keys from the current key phase", any packet. The two
  sentences agree only if the first packet of a phase is always acknowledged, which nobody stated or checked.
- **Class**: C20, RFC scope: an error the RFC allows, taken in a state where the RFC permits what the peer did. The variant: the
  permission stands in another section than the error.
- **Fix**: `kp_tx_step` clears the flag once a packet we send acknowledges a number at or above the lowest received under the
  current keys (`acks_from`, `SpecKeyPhase::first_rx`). By §6.4 every such number is of the phase. It is §6.1's test as we make it for
  our own updates (`may_initiate`: `acked >= first_tx`), seen from the other side. The ACK's ranges need no walk any more.
- **Peers**: ngtcp2 (ngtcp2-sys 0.3.0, `conn_handle_unconfirmed_key_update_from_remote`) has this rule: the largest acknowledged number
  against the lowest of the new keys. quinn-proto 0.11.9 and quiche 0.24.0 clear the flag on any packet sent, with or without an
  ACK. That never closes on a conforming peer either, and misses updates the RFC lets one refuse. Ours takes our ACK as received once sent, as
  §6.2 does ("before it has sent"): a peer that updates again when that ACK was lost breaks §6.1 and is not refused.
- **Catch**: proof, both ways. `KeyPhaseApi::seal_1rtt` ensures `kp_tx_step` exactly, so a test narrower than `acks_from` fails; and it
  ensures that §6.2's own acknowledgment clears the flag, from `kp_inv`'s new clause (the packet that began the phase is not
  below `first_rx`), so the rule cannot become laxer about closing than the RFC's sentence.
- **Evidence**: `crates/quic/tests/key_phase.rs`. Before the fix two of its three tests got KEY_UPDATE_ERROR: an ACK of another packet of
  the phase, and of a reordered one below the trigger. The third holds the error where it is allowed.
- **The class, looked for**: read, every connection error that rests on what we told the peer. The frame errors
  (`allowed_conn_frame_err`) use the largest value we sent: the next packet number (§13.1), the largest CID sequence number
  (§19.16), MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS (§4). None waits for one packet to be received or acknowledged.
