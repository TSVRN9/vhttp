# cl-asleep21: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep20` (290e3ea19), as the task says to take over from it, not from `phase-srv-int`.

## Out: a failed handshake at any `max_ack_delay`
`gone_tls::tls_failed_at` no longer asks that the client's `max_ack_delay` be at most 25 ms or read before the failing datagram.

The route differs from the one cl-asleep20 wrote down (carry the refused batch's `mad_of` through `apply`): a failure of TLS's own adds no
events, so parameters can be missing from the call's start only if an earlier feed of the same call gave them. quictls therefore says of
every state that once TLS has failed, a connection whose TLS record holds lawful parameters has them (`qs_view::failed_heard`, a conjunct
of `peer_told`; the server was already so, no change of behaviour). `mad_heard::lemma_mad_heard` reads it in the shell, and the lemmas that
served only the old condition are gone.

Two shell lemmas were split for the rlimit: `gone_latest::lemma_late_long_from` (9,997,149 on seed 0, the same on the base) and
`gone_tls::lemma_born_mild` (8,016,671 on seed 3). `quictls::qsg::logrx::lemma_receive_tail` is at 8,990,021 on the base as well, with the
same count; its module's proof is unchanged and it is not split here.

## Still in the premise, of `Wake`
- A client that moved (the path branches').
- An end that is not by a close of ours (the client's close or reset, a TLS failure shown only by what was heard).
- A connection that was already ending before our close.
- An end before the last live datagram.

## Item 2 (ends a later act of the packet's unit shows): not proved; what blocks it, by reading
It is two cases, and `took_over` as it stands serves neither.
- **A later `Read`.** `took_far(a, s)` holds, only `ending` comes at a later prefix. `Read`s are mild, so how long the acts keep the
  connection is `kept_for` of the acts up to the packet (`gone_kept`'s `lemma_said_one`). The unit gives only
  `3 p >= ended_for` of that packet (`took_run::took_in`), the **least** over the frames a server may have taken. Needed: that a packet
  whose processing did not end the connection was taken whole, so `p` is at least `kept_cut` of all its frames (`gone_took::lemma_left_kept`
  at `n` = their number), from `quic` through `gone_first::ended_first`. `gone_kept::lemma_end_late`, which cl-asleep18 suggested, does
  not apply: its `last_word` asks a `Sent`, or an act older than the unit.
- **A later `Tls` act.** `heard_act` holds of `Tls`, so `took_far(a, s)` is false with one after `s`: the case needs its own predicate in
  the premise, not a wider `ending` in `took_and_ended`.

## Checked
`scripts/quick.sh` modules, seeds 0-4: `quictls/` qsg::{hello, hello_params, keychg, logrx, feed, pipe, events, accept, gen_why,
tls_step, apply, pump, ops, receive}, qsg, api, api_spec::{qs_view, qs_step}; `shell/` gone_tls, mad_heard, gone_tls_lone, gone_tls_fed,
gone_latest, gone_lead, gone_idle, gone_spread, born_shut, gone_lone. No crate run whole.

Ready at f6d354667.
