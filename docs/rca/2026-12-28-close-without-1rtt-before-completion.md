# No 1-RTT close from a server that could send one (cl-asleep4, 2026-12-28)

- **Defect**: a server whose flight was out, holding 1-RTT write keys (the half-RTT level, docs/design/half-rtt.md) and
  closing before the handshake completed, sent its CONNECTION_CLOSE in Initial and Handshake packets only. RFC 9000
  §10.2.3: "Prior to confirming the handshake, a peer might be unable to process 1-RTT packets, so an endpoint SHOULD
  send a CONNECTION_CLOSE frame in both Handshake and 1-RTT packets." A client that had completed, its Finished lost, has
  dropped its Initial keys and may have dropped what it needs to read the other; the master statement's `Duty::Close`
  asks for a close in every space whose keys there are.
- **Escape**: `close_spaces` took a flag for 1-RTT and `build_close` passed `complete`, the meaning of 1-RTT keys from
  before the send-only level existed. `close_carries_at` read the same `v_live(OneRtt)`, so code and contract agreed.
- **Class**: a new state (keys to send under, none to receive under) added without sweeping the readers of the old flag.
- **Fix**: `build_close` passes `tx_live(OneRtt)`; `close_carries_at` reads `v_tx_open`. Three packets fit the 292-byte
  datagram because the Initial and Handshake ones carry no reason phrase then (`close_reason`). `wf_solo` now says that
  before completion the path's DCID is the client's Source Connection ID, which P6 needs for the coalesced datagram.
- **Catch**: `close_carries` requires a packet at the highest level there are keys to send under.
- **Evidence**: `crates/quic/tests/close_half_rtt.rs` failed with `[Initial, Handshake]`.
- **Still open**: the glue has no 1-RTT key for that packet (docs/areas/cl-asleep4.md, "Open (not Ready)").
