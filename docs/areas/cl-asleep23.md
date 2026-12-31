# cl-asleep23: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep22` (461ebd5b5), as the task says, not from `phase-srv-int`. `phase-cl-joinlives` not merged.

## Out: a later TLS act's end (row asleep-tls-end, its first half)
`lives_asleep_rest` no longer asks `Close` of a Closed connection, its client at one address, that the handshake's failure ended with
no CONNECTION_CLOSE of ours sent (`uses_tls::tls_shut`, `lemma_tls_close`). Also of a connection that the failing datagram created.

cl-asleep22's blocker (no lemma moves `master::rtt` to `h.take(n)`) is gone: `then_rtt::lemma_rtt_then` says the round trip by a
prefix of the history, and by two lives with the same parameters, is that of the whole. **Choice:** the chain
(`gone_tls::lemma_ended_server`) is run on the run *cut at the view*, with lives whose acts are those of the view, and the round trip
is carried back to the final life. The other way (bound on the whole run, moved to `h.take(n)`) would have asked the premise to say
that the client never moved afterwards. For this `gone_tls`'s lemmas now take the judged acts as a parameter and say
`acts_home` of them instead of `one_address` of a finished life. No server fault found.

A note for the next one: an rlimit failure here was, each time, either a fact the helper did not state (`i <= u2.len()` where
`==` was needed, `viewed_tls` left out of an `ensures`) or a flaky query in a long body. `assume(false)` after successive lines, run
with Verus directly (no `--no-cheating`, never committed), found them; splitting the body fixed the flaky ones.

## Not done: ends before the last datagram (asleep-tls-end, second half)
Read, not proved. The exclusion needs the first ending prefix to be where the server ended: if `must_close` holds at act `e` inside
unit `m`, it holds of the acts at the end of unit `m`, so the slot is not Open there. By arm of `must_close`:
- a packet refused or with a breaking frame: monotone, trivially (`still::lemma_packet_one` shows the step);
- TLS stopped: sticky (`gone_tls::lemma_stopped`);
- the client's transport parameters: `peer_params` takes the *last* `PeerParams` event, so it needs that TLS emits one only. No lemma
  says so of the fold over a whole life; tls's handshake state machine is where to get it;
- CRYPTO left behind: needs that bytes TLS holds at a level it left stay held;
- HTTP/3: needs `rfc_h3_close` and `request_ends` monotone as a stream's bytes grow.
No lemma of these was added: without the exclusion they would have no caller.

## Not done: what `uses_wake::closed_first` leaves of `Wake`
Read, not proved: an end by the client's close or reset or by TLS alone, a connection already ending before our close, and a
client that moved (the path branches). The blocker for the first three: `Wake` needs the end of the period *not before* the server's
timer, so a lower bound on `kept_for` of the first ending prefix. `uses_wake::lemma_period_by` takes it from
`gone_early::lemma_end_exact` (`3 pto == kept_for`), whose `last_word` asks that the ending unit heard nothing after the last datagram of
an open connection. An end by the client's close is a packet, so it needs that equation for a unit that took packets; what
`took_run::app_kept` has of such a unit bounds the other way (`3 pto >= kept_for`).

## Checks
`then_rtt`, `gone_tls`, `gone_tls_lone`, `gone_tls_fed`, `uses_tls`, `uses_rest`, `uses_ended`, `assembly`, `gone_idle` of shell,
seeds 0-4; `cargo test -p shell`; textgate, proof-callers, stub-gate, check-quotes, duvet, comment gate. No whole-crate run.
Not run: cost-charge, gates-wired, requirements, exec-callers, ask-sites, deps-gate, mutants, prepush. `carryovers.sh` reports the
roadmap cell of phase cl-rulings, which this branch does not touch.
