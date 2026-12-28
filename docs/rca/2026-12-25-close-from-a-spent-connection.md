# A closing connection could send its close with a packet number space used up (mm-spent-silent, cl-r9, 2026-12-25)

Found by proving `spent` (master clause D4) of a closing connection, which no proof had read before.

- **Defect**: RFC 9000 §12.3: a sender whose packet numbers are used up MUST close "without sending a CONNECTION_CLOSE frame or any further packets". `build_close` gave up when a space it was about to write the close in had no
  number left. Before the handshake is complete the server may send 1-RTT packets already, and the close goes in Initial and Handshake packets, so a used-up 1-RTT space was not looked at, and the close went out. It takes 2^62 1-RTT packets,
  or 2^32 never acknowledged, before the client's Finished; no client brings that about in practice.
- **Escape**
  1. quic's `ensures` had the silence of an open connection only (`v_send_ends`). For a closing one it said which packets the close is in, not what must hold for it to go.
  2. The master theorem's `room_kept` asks only of the spaces a datagram has a packet of. The rest was an open row, which said so.
- **Class**: a MUST NOT over the whole connection, checked where one space is written.
- **Fix**: `build_close` asks the question an open connection asks (`pns_left`: every space in use, the 1-RTT one from when it may be sent in) before it writes anything, and else ends in silence (`close_unnumbered`).
- **Catch**
  - quic `p9c::nums_left`, in `close_tx_ok`: any datagram `poll_transmit` returns, of an open or a closing connection, comes from one of which every space in use can number a packet more.
  - quictls `qs_nums::nums_told`, in `transmit_step`: the same by the connection's log. A space not in use is one that a Handshake packet or the handshake's end put behind it, so no code can call a used-up space unused.
  - shell `spent::dgrams_unspent`, a conjunct of `accounts_proved`: of the server's own lives, by their acts.
- **Evidence**: `shell::critic::spent`: `lemma_worn_handshake_rejects`, `lemma_numbers_out_rejects`; test `quic/tests/aead_limit_hs.rs` `a_closing_connection_at_the_limit_is_silent`.
- **Left**: row `cl-spent-ack`: that four bytes tell a number more is proved too (`spent::size_left`), but for a close after an ACK frame that came too late to be read, with a clause for a ruling.
