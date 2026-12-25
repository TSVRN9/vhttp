# cl-ensures4: four facts quic had to ensure, and their lifts

Brief R2 of docs/areas/cl-mplan.md, on cl-tlsens3 and cl-owes2b.

| Row | State | Where |
|---|---|---|
| **mm-update-acked**, quic | proved: a `Named` event comes from an ACK frame of a packet processed, and h3's pump leaves the recovery history as it was | quic `api_spec/ld_from.rs`, `ld_from` in `conn_took_logged`; `conn_rec_same` in `h3s_ensures_pump` |
| **mm-update-acked**, the rest | open: quictls' 1-RTT numbers and history over `v_fed_kept`, then `gen_acked` over the lives | row mm-update-acked |
| **mm-dgram-shape** | closed | quic `one_rtt_last` in `transmit_ok`; shell `shape_ok` in `gens_led` |
| **mm-initial-close** | closed | quic `conn/rx_gone.rs`, `v_dgram_in`; quictls `taken_same`, `sealed_in_use`; shell `!discarded` in `sealed_ok` |
| **mm-close-gen** | open | row mm-close-gen |

## Decisions

- **The Initial space is said exactly, not bounded.** `v_dgram_in` has an equality: live after the datagram if it was live before and no Handshake packet of it was processed. Both directions are used: that it goes
  (B5), and that it stays without a Handshake packet, so the Handshake keys are there when a close needs them (`qs_keyed::keyed`).
- **`spaces_kept`, `rx_ev_recorded` and `rx_burst_step` read the record of Handshake packets only while the connection is open.** A packet that ends the connection is not recorded, and yet takes the Initial
  space. What they said of a connection that is over is in `v_dgram_in` now, of the packets processed instead of the packets recorded.
- **A refused packet discards nothing.** One refused before its frames are judged was not successfully processed; the log has it as `Bad`, and `gone` counts `Got`.
