# cl-echofull: a PATH_RESPONSE or HANDSHAKE_DONE owed with every record in flight (row echo-held-records)

| Step | What | State |
|---|---|---|
| 1 | The close for a PATH_RESPONSE; `Duty::Echo` without `tracked < MAX_RECORDS` | built |
| 2 | The same for HANDSHAKE_DONE and `Duty::Done` | open |

## Rulings

- **Where the close is** (coordinator: close; the rest is ours). The glue closes before a poll: at `transmit`, if the connection is
  open, every record is in flight and a PATH_RESPONSE is owed on some path (`conn_table_stuck`), it closes with INTERNAL_ERROR and then
  polls (`qs_poll_close`). A poll that sends nothing fills no table, so after it no open connection is stuck: that is what
  `settled::owes_none` says at a wait, and why `Duty::Echo` needs no condition on the records.
- **The ground** (`master::errors::full_table`): at some act `n` the table holds `MAX_RECORDS` or more packets by the acts
  (`tracked`), an echo is owed, and every datagram sent from `n` on holds only closes. It is `may_close`'s, of INTERNAL_ERROR only.
  `tracked` counts by the acts, which have no fewer packets outstanding than loss recovery has records (`table_at`).
  Witness `critic::table_close::lemma_brim_close_witness`; rejects `lemma_room_close_rejects`.
- **quictls's reason for a close** takes a witness pair (`why_known`: the AEAD limit, the table), so that a close of INTERNAL_ERROR with
  no reason in the connection's record stands over a full table (`shell::tabled`, `tabled_chain`).

## Where it is proved

- Every close of INTERNAL_ERROR in a datagram of every life is known from the acts: `tabled::lemma_tabled` (induction over the run;
  `tabled_chain` is one transmit's chain of states). A closing connection with no close sent: `over_why::lemma_table_why`.
- No full table with an echo owed at a wait: `settled::owes_none`, `rest_echo::lemma_echo_records`.

## Open (2026-12-29): not proved, do not merge

The table-full ground is the only ground of `close_known` that loss recovery's acts change. The proof says why a connection is over of the
plain lives (no `Acked`, `Lost`) and carries it to the whole ones (`blind_rest::lemma_known`). For this ground that is false: a plain life counts
every packet sent as outstanding, so its table may be "full" where the whole life's is not, and an existential (`end_known`, `shut_from`,
`end_shown`) may pick just that reason.

Failing on the merged tree (changed modules and users, rlimit 4): `blind_gone` (`lemma_rest_shown` precondition, `lemma_rest_said` rlimit),
`shut_ticks::lemma_reason_fine` (precondition), `ran_out::lemma_cut_call` and `sent_ids::lemma_step_logs` (name `qs_aead_close` where the glue's
poll is now `qs_poll_close`; `lemma_cut_call` also needs a fourth way to be cut). `blind_gone`'s failure is not the merge's: 6fc92cb45 was
checked without it. Behind these, `master::was_over` of plain lives is carried over in many more modules (`tokens_here::lemma_blind_given` and its
callers), which no run has reported because they pass the premise on.

Ways out, none built:
1. Carry the whole life's full table with every such reason, as `shut_silent::over_moves` does for one chain. Many modules, two lives in each spec.
2. An act the account writes into both kinds of life where the glue closed for a full table: the ground reads the act, so it carries over as the
   others do, and a proved clause (not `acts_allowed`, which is a premise) says the table was full there. Changes the statement's `Act`: needs a ruling.

### Second gap (2026-12-29): a transmit cut by the table close has no window bound

The integrator ruled the first gap: read the full table off the run, as a disjunct beside `close_known`. Not built. Reading the proofs for it showed
a second one that the ruling does not reach.

`qs_poll_close` can close at a later poll of the same transmit that sent a datagram which `takes_reserve` (that datagram took the last record, a
PATH_RESPONSE still queued). `woven::whole_one` records no act of loss recovery for a unit that ends not open, so for such a datagram
`fits_run` asks `ran_out::data_cut`, and `home_fits::fits_in` excuses it only if the life `ran_out` (packet numbers, AEAD). A full table is neither.
`ran_out::lemma_cut_call` therefore does not prove; widening the excuse is not open. Ways, none tried:
- `whole_one` records the recovery acts of the polls before a table close (proof only; `rooms`, `fits_run` and the weave lemmas assume the unit's
  last state is open);
- the glue does not close for the table in the call that sent such a datagram, and something else makes sure it still closes before the server sleeps.
