# cl-tlsens2: the keys and HTTP/3's state, of the server's own lives

What quictls ensures at each step, carried to the lives (`story::accounted_by`). Follows cl-tlsens (C2). Ghost code only.

| Clause | State | Where |
|---|---|---|
| **C2** TLS's run is RFC 8446's server on what the life read | proved (cl-tlsens) | quictls `ran_ok`; shell `ran.rs` |
| **B2** each act names the key generation of each packet | proved | quictls `tx_sealed` in `transmit_step`; shell `sealed::unit_gens`, in `exact::sent_next` |
| **B2** a datagram as long as its packets is `wire` of its act, under keys the acts gave | proved | `master::dgrams_sealed`, in `accounts_proved`; `sealed.rs` |
| **B2** every datagram is as long as its packets | open | needs quic, below |
| **B5** no packet under discarded keys (`!discarded`) | open | needs quictls, below |
| **B4** we update our keys only when `gen_ok` allows it | open | below |
| **D1, D2** a close has its reason, a violation closes | open | needs `h3_seen` of the acts, which session fed proves (phase-cl-fed) |
| **E6** `moves` | open | the same |

E2 and the fold `h3_seen` are session fed's now. Order here: B5, B4, then D1, D2 and E6 on fed's `h3_seen`.

## Decisions

- **The generations are read off the states the unit passed through** (`unit_gens`, over `recovered::chain_of`), not looked up in the key phase's list of packets sent (`kp.tx`): the state a datagram was
  sent from has the keys it was sealed under, also when the connection has since dropped them. An act then names them by equality, and `critic::exact` refuses any other.
- **`tx_sealed` names keys by the log** (`key_is`), as `may_take` does for what is received. The acts' keys are the log's by the lemma of the receiving side (`heard_fold::lemma_keys`).
- **`dgrams_sealed` is split out of `life_ok`**, as `numbers_rise` was: `life_ok` still asks all of it (`critic::sealed::lemma_life_sealed`).
- **It speaks of a datagram as long as its packets**, because quictls's seal passes over a packet it has no keys for and the log keeps it (docs/rca/2026-12-24-logged-not-sent.md). To take such
  packets out of the acts would break `sents(acts) == sent_log` and the recovery histories built on it, and would hide the packet instead of ruling it out.

## Needed of quic (crates/quic is another session's)

1. In `conn_step_poll_transmit`, of the datagram returned: every packet is of a level whose keys TLS gave. A Handshake packet, so, only once TLS has written at the Handshake level (`v_tls_out().h` not empty).
   Today a close before that builds an Initial and a Handshake packet.
2. The 1-RTT packets sealed while closing stay within the confidentiality margin: at most `conf_limit() - ku_close_at()` closes under one key. Else a close past it is an empty datagram.

With both, quictls ensures `out.len() == packets_len(..)` in `transmit_step`, and the premise in `sealed_ok` goes.

## Left in quictls and the shell

- **B5, `!discarded`**: two facts at every view, whatever the phase (`taken_same` has them while Open only): Initial keys held means no Handshake packet in the log; Handshake keys held means TLS is not done.
  Then `all_keyed` (in `qs_sealed::lemma_whole`) and `heard_fold::lemma_in_use` give the clause.
- **B4**: `may_initiate` (`qs_kp.rs`) in terms of the acts: a packet of the current generation acknowledged (`gen_acked`), and `gen_got` for the client's. The acts have the generations now.
- **D1, D2, E6** read `h3_seen` of the acts as HTTP/3's state: merge phase-cl-fed for it. D1 needs D3 too (quicens2).

## Where this stops

B2 is the landable piece: B5 and B4 need new invariants in quictls, D1, D2 and E6 need `h3_seen` (phase-cl-fed has it now), and each would double the work. Next: B5, then B4.
