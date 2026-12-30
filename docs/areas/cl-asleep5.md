# cl-asleep5: the `Close` arms of a connection that is no longer open

Follows cl-asleep4 (its note has the cases). Branch `phase-cl-asleep5`.

## Done

**The clause: a close in a Handshake packet is owed only once the client may have the keys** (ruling of the coordinator, RFC 9000 §10.2.3).
`close_wanted` asks `master::hs_offered` for that space: a Handshake packet went, or an Initial packet with CRYPTO bytes went once TLS had
written its Handshake flight. The Initial close stays owed. Critics: `critic::ends::lemma_close_initial_alone_after_hello_rejects` and
`lemma_refused_hello_silent_rejects`.

Choice made here, for the coordinator: the ruling reads "an Initial packet with a CRYPTO frame (the ServerHello)". Our TLS also sends a
HelloRetryRequest, which is CRYPTO in an Initial packet with no Handshake keys behind it, so the clause asks for the flight too
(`tls_messages(.., Level::Handshake).len() > 0`). Without that a server that sent a HelloRetryRequest and then refused the second
ClientHello would owe a close that the client cannot read.

**After a close** (`quic`, `api_spec::held`): `close_hs`: a connection that sent a close is open no more, and one went in a Handshake packet
unless the handshake was complete, or TLS had written no flight and no Handshake packet had gone. The shell takes it for a connection whose
TLS answered no flight (`uses_held::no_flight`, `lemma_flightless_close`), and `lives_asleep_rest` excludes that case.

## Open

- **TLS answered its flight and the connection closed before any of it was written** (TLS's answers carry a refusal we make, such as a bad
  transport parameter). No Initial CRYPTO goes after that, so `hs_offered` is false and nothing is owed, but the premise still assumes it: to
  show it takes the order of the sends and TLS's answers over the run (a CRYPTO packet left an open connection, whose stream held the
  flight). `quic` and `quictls` have it for one moment only (`qs_ate::all_queued`, open connections).
- **A closing connection that a Stateless Reset drains** is recorded now (`exact::reset_now`: `Act::Reset` for a connection that was open or
  closing), so it is `closed_by_them` and owes no `Close`. It is recorded where the logs show the token as one to take
  (`rfc_resets::reset_told`). The first obstacle of cl-asleep4's note was not in the way: the condition is read off the drained
  connection. The second was: `gone_lift::why_state` now takes a connection to drain since it was open only if the unit that ended it left it
  draining, so `gone_reset` (which said every reset did) is gone. That is a `gone_*` change, for whoever holds those to see at the merge.
  `timely`'s two private lemmas and `closed_h3::lemma_slot_ended` allow the act. Not proved: that every such drain shows its token. `quictls` promises only
  `token_told` for it (`resets::drained_by`); `rfc_tokens::lemma_held_given` gives what is missing, except where the packet that closed
  the connection also carried, behind the error, a NEW_CONNECTION_ID that retires the ID. There `reset_told` is false and `reset_ok`
  would refuse the act too, so the premise still assumes it.

## Checked
Seeds 0-4 on the changed modules and their direct users (all of `shell` once on seed 0), `cargo test`, and the cheap gates. `carryovers.sh`
fails on a merge in the history (e8b4df42b names phase-cl-asleep4-spent, which is no phase of docs/roadmap.md): left to the merge.
