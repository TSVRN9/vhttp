# cl-asleep25: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep24` (e98bd3389). The task's first command names `phase-srv-int` (ac86bf544), which has none of the
`cl-asleep` work, so the takeover base was used. No change to master, no premise added, no server fault found.

Ready: 96edbf2cf (the case below). `quick.sh` of `uses_drain`, `uses_rest`, `uses_wake`, `gone_first`, `gone_lead`,
`gone_took`, `took_run`, `ended_took`, `uses_took`, `took_case`, `gone_wake`, `took_over`, `slept`, `home_wake`,
`home_first_wake`, `assembly`, `critic::gone`, `critic::get::lost` of shell, seeds 0-4: the dearest fn 6.03M.
`cargo test -p shell`; textgate, proof-callers, stub-gate, check-quotes, duvet, comment gate. No whole-crate run.

## Out: `Wake` after the client's close, or after a packet of theirs that had to end the connection
`uses_drain::shut_by_packet`, `lemma_wake_drain`. Of a client at one address: we had sent no CONNECTION_CLOSE; the last packet
taken (`gone_first::took_far`) is the client's close, or breaks a rule or fails TLS; nothing was `spent` before it. Of a
connection that is Closing, or Draining and counts no close of ours.

The argument, as the route in docs/areas/cl-asleep24.md:
- `first_ended`, `led_pto` and `took_in` now say `gone_first::long_pto`: with one path, three PTOs of the state the unit left are
  no more than `ended_for(.., true)` of the acts up to the packet.
- So the unit that ended it set a deadline within that period (`lemma_left`), and no later unit moves it: a connection that is
  not open and counts no close keeps its deadline (`lemma_run_still`).
- `Wake` is owed at `end_at`, which is the period of the first ending prefix, and none before the packet ends
  (`unended_upto`). The timer is no later than the deadline (`lemma_wake_none`).

### What the case leaves
- Draining with a close counted that the connection's log does not have. The code counts only what `transmit` sends, but no
  relation quic exports says so of a move from Closing to Draining in the same call. It would take one more clause in quic.
- A reason that only a `Read` after the packet shows (HTTP/3 read the bytes). `uses_took::took_and_ended` has the reading act
  `t` for `Close`; `Wake` needs the same.

## Still asked of a client at one address
From the exclusions of `uses_rest::lives_asleep_rest`:

| duty | state | what is left |
|---|---|---|
| `Wake` | Closing, Draining | ended by a `Read` after the last packet; by a stateless reset; by TLS or HTTP/3 with no packet; our close after another end; after `spent`; the Draining remainder above |
| `Close` | Closing | one with no close sent that `uses_held::close_held` does not cover |
| `Close` | Closed | ends that `spoke_and_ended`, `took_and_ended` and `tls_shut` do not cover |
| received (`uses`) | not open, no end shown, `unshown` | none owed: asked by the premise's second half |
| other than `Wake`, `Close` | Open | what `settled_duty`, `hs_settled`, `queued_duty`, `again_owed`, `unarmed_duty` and `rested_duty` do not cover |

A client that moved waits for the path branches.

**The largest of these by far** is the ordinary one: a packet of the client's breaks a rule and we answer with a
CONNECTION_CLOSE. `closed_first` asks that every ending prefix of the acts has our close, which the prefix up to the bad packet
has not, and `shut_by_packet` asks that we sent none. The first ending prefix is the packet's, so the period counts from its
time, while quic restarts the deadline at the first close sent (`shut::conn_shut`). So the case needs the close to have gone
before the next clock read: what `uses_close` proves for the `Close` duty is the place to look. It does not always: `uses_held::close_held` excuses a
close that the amplification limit holds, and one sent later restarts the deadline past `end_at`. Whether a run of ours does
that was not checked. Read, not proved.

## `spent` (`ended_arms::unended_left`): a finding on the statement, not proved
`master::ending` holds from the first prefix at which `spent` held, for ever. Our server can be `spent` and still open: it
closes at the start of the next `poll_transmit` (`quic::conn` `no_pn_left`), not in the call that sealed the last packet. Two
arms can then stop holding before that call:
- the Initial or Handshake key sealed all it may, and the space is then done (its keys discarded);
- 1-RTT is `untold` (2^31 numbers past the largest acknowledged), and an ACK arrives.

Then the server goes on, lawfully, and the statement has it ending. Neither history can be excluded by an invariant, and both
take millions of packets. Row `asleep-spent-transient`. The other arms could be proved (a 1-RTT count at `PN_MAX` is monotone
against `dgrams_unspent`; `untold` of Initial and Handshake cannot be, `spent::lemma_told_early`); alone they drop nothing
from the premise's `requires`, so this was not done.
