# A close under Handshake keys after the handshake was complete (cl-tlsens3, 2026-12-24)

- **Defect**: when the client's Finished arrived with more Handshake CRYPTO bytes behind it (trailing, or past a gap), TLS was Complete, but `close_unread` closed the connection before telling it so. The
  Handshake keys were still held, the 1-RTT ones were not in use, and the CONNECTION_CLOSE went out in a Handshake packet. RFC 9001 §4.9.2: "An endpoint MUST discard its Handshake keys when the TLS
  handshake is confirmed", which at the server is when it is complete (§4.1.2). RFC 9000 §10.2.3 has the close go in a packet the client can surely read; a client that has completed can read 1-RTT, so
  nothing false reached it.
- **Escape**: `qsg_done_ok` (TLS Complete exactly when 1-RTT is live) was said of an Open connection only, so the one path that closes between the two was free to break it. Two tests had pinned the wrong
  level: `finished_trailing_bytes_pv` and `gapped_handshake_at_one_rtt_pv` asserted a Handshake close, written from what the server did and not from the RFC.
- **Class**: C12. An invariant excused by "while Open" where the rule has no such excuse: closing and draining connections still hold keys and still send.
- **Fix**: `close_unread` completes the handshake first (`tell_complete`), then closes.
- **Catch**: `qsg_done_ok` says of any phase that Complete has 1-RTT live; `shut` requires it, so every close in the glue must have told the connection. The old `close_unread` does not meet it.
- **Evidence**: `scripts/dev.sh` refused `shut`'s callers until each showed it (`QuicServerG::superseded` and `tls_failed` had to prove it too). Both tests now assert the 1-RTT close, no Handshake close, and
  that only the 1-RTT keys are left.
- **Sweep**: the Initial keys have the same shape of fault, in quic: a first Handshake packet whose own frames close the connection leaves them in use (docs/areas/cl-tlsens3.md, "Needed of quic", 3).
