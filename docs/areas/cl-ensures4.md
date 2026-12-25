# cl-ensures4: four facts quic had to ensure, and their lifts

Brief R2 of docs/areas/cl-mplan.md, on cl-tlsens3 and cl-owes2b.

| Row | State | Where |
|---|---|---|
| **mm-update-acked** | closed | quic `api_spec/ld_from.rs` (`ld_from` in `conn_took_logged`), `api_spec/ld_told.rs` (`named_told` in `conn_inv`), `conn_rec_same` in `h3s_ensures_pump`; quictls `acked_since` in `tx_turned`; shell `phase.rs`, `gen_ok` in `gens_led` |
| **mm-dgram-shape** | closed | quic `one_rtt_last` in `transmit_ok`; shell `shape_ok` in `gens_led` |
| **mm-initial-close** | closed | quic `conn/rx_gone.rs`, `v_dgram_in`; quictls `taken_same`, `sealed_in_use`; shell `!discarded` in `sealed_ok` |
| **mm-close-gen** | closed | quic `opens_1rtt`; quictls `rx_logged`, `updates_by`, `tx_turned` of every step; shell `gens_led` of every datagram |

## Decisions

- **The Initial space is said exactly, not bounded.** `v_dgram_in` has an equality: live after the datagram if it was live before and no Handshake packet of it was processed. Both directions are used: that it goes
  (B5), and that it stays without a Handshake packet, so the Handshake keys are there when a close needs them (`qs_keyed::keyed`).
- **`spaces_kept`, `rx_ev_recorded` and `rx_burst_step` read the record of Handshake packets only while the connection is open.** A packet that ends the connection is not recorded, and yet takes the Initial
  space. What they said of a connection that is over is in `v_dgram_in` now, of the packets processed instead of the packets recorded.
- **A refused packet discards nothing.** One refused before its frames are judged was not successfully processed; the log has it as `Bad`, and `gone` counts `Got`.
- **mm-close-gen needed no history of the closing datagram.** The step that ends a connection starts from an open one, where the generation was known already. The gap was after it: a closing connection went on
  opening packets (docs/rca/2026-12-25-keys-turned-after-the-end.md). It opens none now, so its generation stays, and the exceptions for connections that are over went from quictls and the shell.
- **The acknowledgement is an invariant of the connection, not a clause of each step.** `named_told` (in `conn_inv`) says of the whole history that each Largest Acknowledged in it is one an ACK frame of a packet
  processed names. quictls has `conn_inv` wherever it reads the largest acknowledged, so nothing of h3's or quictls' steps had to say how the 1-RTT numbers move, and `v_fed_kept` stays as it was. It holds of a
  connection that is over too. R1 can read `named_told`, or `theorem_acked_told_rfc9001_6_1` for the packet acknowledged having been sent.
- **Which packets are of the key phase is read off the numbers.** quictls knows a phase by its first packet number; the shell's acts name a generation. `in_phase` (shell/phase.rs) joins them: numbers only rise
  (`pn_inv`), so when a phase gets its first packet every earlier one is below it.
