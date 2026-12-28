# cl-held: the two places where our server made `lives_asleep` false

| Row | What | State |
|---|---|---|
| mm-loss-time-kept | an eviction left the loss time of the packet given up | mended for the 1-RTT space after the handshake (`conn/rec_room.rs`, `rs_relose`; docs/rca/2026-12-27-loss-time-outlived-its-packet.md); open, narrowed |
| echo-held-records | a PATH_RESPONSE or a lost HANDSHAKE_DONE held with all 1024 records in use | open |

## echo-held-records: what is read, not yet built

Data stops at `N_DATA` = 992 records, so only path datagrams and probes take the table past it.

- **Proposed**: while the records in flight are within `MAX_PATHS` of `N_DATA`, a packet with a PATH_CHALLENGE is passed over unacknowledged (`gate_packet`, as for `MAX_RESPONSES`). Path datagrams then never take
  the table past 992, so neither frame waits for a place. It is a new excuse in the statement for what RFC 9000 §8.2.2 has sent at once (MM-102 refused one for the table), so it needs a ruling too. HANDSHAKE_DONE has its own send gate since cl-lift2-echo (`cc_gated`).
- **What it takes**: a new arm of `master::passed_over`, with its critic, and for `accounts_proved` that `tracked` is at least the records in flight for any life at any datagram. `home_fits::lemma_tracked` has that only for
  a client at one address with an empty backlog (`seen_all`). Not tried.
- **Not taken**: a larger table (path datagrams of an unvalidated path need no padding, so their number per path has no useful bound); a close (needs the same proof, and a reason that no RFC asks for).
