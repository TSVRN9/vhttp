# cl-asleep22: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep21` (b85775bc6), as the task says to take over from it, not from `phase-srv-int`.

## Out: an end that a later `Read` of the packet's unit shows
`uses_took::took_and_ended` no longer asks that the packet itself be the first ending prefix: it may be a `Read` after it, with no clock
read between (`uses_took::reads_on`). `took_read::lemma_packet_end` counts the period from that `Read`.

cl-asleep21 expected the bound on the whole packet to need `quic` and `quictls`. It does not: after a unit that left the connection not
open, a `Read` exists only if HTTP/3 closed it, and then `gone_first::first_ended` already gives `3 p >= kept_for` of all the packet's
frames (`app_closing`). `took_run::app_kept` carries that to the premise. Only `shell` changed.

## Item 2, an end a later TLS act shows: not proved; blocked by the round trip over a history prefix
The bound on the PTO a failed handshake leaves is proved, but only over lives that are the run's own (`gone_tls::lemma_ended_server`:
`ls[j].acts == whole_of(run, units, units.len())[j]`, `one_address(h, ls[j], x)`). The premise judges the history until the clock read,
`h.take(n)`. Two ways in, both tried by reading, neither cheap:
- **Run the chain on the run cut at the view.** Then `ls` must hold the cut run's acts, while `took_and_ended` speaks of the life with
  all its acts: every function of `ending` and `end_at` would need a lemma that it ignores `Life::acts`. There is none (`blind.rs` has
  `tls` and the facts of `same_life`, which compares stripped acts whole, not a prefix).
- **Run it on the whole run and move the bound to `h.take(n)`.** `still::lemma_folds_then` moves time, frames and `tls`;
  nothing moves `rtt`, which is a mutual recursion over `rtt_acked`, `fate`, `news_eliciting` and `too_old`. That transfer lemma is the
  missing piece. With it, `uses_ended::lemma_end_over` closes the case: it needs only `kept_for` of the acts through the unit to be over.
  The client must then never have moved (`one_address` of the whole life), which the premise would say.

A connection born by the failing datagram also has no slot at the unit's start, so the waiting bound (`took_run::lemma_packet_waited`,
which reads `ends::ended_in` of the two slots) needs its own proof there.

## Item 3, ends before the last datagram: not started
As cl-asleep18 wrote: `end_at` counts from the first `ending` prefix, so `must_close` must be monotone over prefixes, arm by arm
(`still::{packet_must, app_must, hs_must}`).

## Item 4, what `uses_wake::closed_first` leaves of `Wake`: not started
An end by the client's close or reset or by TLS alone, a connection already ending before our close, and a client that moved (the path
branches').
