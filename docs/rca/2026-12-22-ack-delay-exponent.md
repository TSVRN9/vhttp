# The peer's ACK Delay was used without its exponent

Defect: the RTT sample of an ACK (`rec_step_sample`, `on_sample_b`) took the ACK Delay field as microseconds. RFC
9000 §19.3: "It is decoded by multiplying the value in the field by 2 to the power of the ack_delay_exponent
transport parameter sent by the sender of the ACK frame". With the default exponent 3 the delay was read as an
eighth of its value, so `smoothed_rtt` and `rttvar` were too high by most of the peer's delay and every PTO too
late. Fixed in d0f8197a.

Escape: the recovery spec named the frame's raw field `ack_delay` and the exec code matched it, so the proof held:
spec and code shared the reading. The rule had a citation, at the frame parser, which returns the field and decodes
nothing; the parameter was parsed, validated (at most 20) and stored, and no gate asks whether a stored parameter
is ever read. No test gave a nonzero delay to an RTT sample.

Class: C6 (a MUST not in any proved statement), here behind a citation that did not say it.

Catch: a proof obligation. `ack_delay_us` transcribes the sentence and carries its quote; `AckTp` brings
max_ack_delay and the exponent into the recovery step together, and `conn_step_on_datagram` says the step runs with
`v_peer_ack_tp_spec`, the peer's own parameters. For the class, a citation that does not state its sentence: every
citation of RFC 8446, 9000, 9001 and 9002 was read against its ensures on 2026-12-22, and what fell short is a
`dq-*` row. No tool can judge a sentence against a formula, so this reading is a review, not a gate.

The others of its kind, a received number that needs a unit or scale, read in the same pass: the peer's max_ack_delay
and max_idle_timeout are milliseconds (RFC 9000 §18.2) and reach every deadline only through `spec_ms_to_us`
(`v_peer_mad_spec`, `v_idle_term`); our own ACK Delay is written with our exponent (`ack_delay_field`); before the
peer's parameters arrive its exponent is 3 and its max_ack_delay 25 ms, §18.2's defaults (`v_peer_ack_tp_spec`). Each
is named in a relation of the connection's API, so code in the wrong scale does not verify against it.

Evidence: `rec_step_sample`'s delay argument is `ack_delay_us(field, exponent)`, so code that passes the raw
field owes a proof that the two are equal, false for any exponent above 0 (read off the relation; not run as a
mutant). Test `ack_delay_is_decoded_with_the_peers_exponent` (crates/quic/tests/ack.rs) covers the decoder with
exponents 0 to 64 and above.
