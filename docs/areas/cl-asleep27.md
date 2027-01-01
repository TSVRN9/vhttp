# cl-asleep27: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep26` (18c651693), as the task says. `phase-srv-int` not merged. No change to master, no premise added, no
server fault found.

## Out: `Wake` where TLS ended the connection (`uses_tls::tls_broke_shut`, `uses_tls_wake`)
An ALPN or transport parameter mismatch, or a ClientHello that TLS refuses: Closing or Draining, our CONNECTION_CLOSE sent or not,
any count of closes. Also where the connection's first datagram failed the handshake, and where it took more than one.
Excused for `!lc.lc.choice_spec()`, which holds of every TLS failure: a crypto error or TRANSPORT_PARAMETER_ERROR is not
`by_choice` and nothing marks it `may`, so no send of ours restarts the period. The server's runs are not excluded by that
condition, but no lemma says so.

The failing unit left the period three PTOs from its clock read, by the one path's PTO. `end_at` counts from the act at which the
failure shows, by the longest PTO until then:
- the PTO is exactly the one the acts give, not only no less: `mad_heard::lemma_mad_heard` now says the max_ack_delay is the one
  TLS read (it said no less), and `gone_tls::period_of` carries it, the round trip and the deadline up from the failing call.
- the act that shows the failure is at a time no earlier than the unit's clock read: for a connection that was there, TLS had not
  failed by the acts of the view before; for a new one, its first unit adds no `Tick`.

## Still in the premise, the most ordinary first
- `Close` of a connection not open, and no close sent, that the named cases do not cover. The task put these rows first. This area
  took the TLS `Wake` first, since a run with an ALPN mismatch is more ordinary than any of them: Closing needs a client that
  moved or a packet number space run dry (`uses_held::close_held`), and Closed a breach in a datagram's later packet, a TLS
  failure beside packets that leave the round trip unreadable (`gone_tls::quiet_end`), or a client that moved.
- `Wake` ended by a stateless reset; after `spent`; our close by choice after a later clock read than its packet; an end that
  only a `Read` after a later clock read shows.
- Other duties than `Wake` and `Close` of an open connection that the premise's named cases do not cover (cl-asleep25's table).

## Checked
`quick.sh` on shell `uses_tls_wake`, `uses_tls`, `gone_tls`, `mad_heard`, `uses_rest`, `uses_drain`, `shut_ticks`, `assembly`,
`critic::premises`, seeds 0-4: all verified, the dearest fn 7.71M (`uses_tls::lemma_tls_why`). `cargo test -p shell`; textgate
(its pins gain `uses_tls_wake`), proof-callers, stub-gate, check-quotes, duvet, comment gate. No whole-crate run.

Near the cap: `uses_tls::lemma_tls_why`, `lemma_tls_acts`, `lemma_cut_failed`, `lemma_cut_base` (7.2M to 7.7M). `lemma_tls_acts`
and `gone_tls::lemma_call_rtt` went over 8M with the change and were split.
