# cl-asleep24: the master theorem's premise `lives_asleep_rest`

From `phase-cl-asleep23` (24aa8e881), as the task says. `phase-cl-joinlives` not merged. No change to master, no premise added,
no server fault found.

Ready: 05a17b753 (all the cases below). `quick.sh` of each changed shell module, its users and `h3::api_spec::h3_uni_on`, seeds 0-4;
`cargo test -p shell -p h3`; textgate, proof-callers, stub-gate, check-quotes, duvet. No whole-crate run. The comment gate was not
run on the last two code commits.

## Out: ends before the last datagram (row asleep-tls-end, second half), all arms of `must_close`
`uses_ended::spoke_and_ended` no longer asks that no prefix of the acts until the last datagram sent had to close. It asks
`ended_arms::unended_left`, which is `master::spent` alone. The argument: a reason that holds of a prefix holds of the whole acts,
and `master::errors_end` (proved of every life) then says that the datagram sent after it carries closes only, against
`live_act`. So `ended_arms::lemma_unended` gives the old `unended_upto`.

| arm of `must_close` | why it stays |
|---|---|
| a packet refused or with a breaking frame | the acts of the packet are still there |
| TLS stopped | sticky (`gone_tls::lemma_stopped`) |
| the client's transport parameters | TLS reports them once (`lemma_tls_once`, over the drain of `spec_on_crypto`) |
| CRYPTO data left behind | what would take it away fails TLS (`lemma_behind_on`) |
| HTTP/3: unidirectional, request, critical streams | stream bytes only grow, so the errors stay (`ended_h3::lemma_app_front`, `h3::api_spec::h3_uni_on`); asks `reads_heard` of the final life (`blind::lemma_blind_heard`) |

The HTTP/3 arm needs the acts' reads to be in the bytes the server was given (`ended_h3::reads_fine`); `uses_ended` has it of the
final life.

## Out: the same of a connection that a packet ended
`uses_took::took_and_ended` asked that nothing had to end the connection before the read `t` that ends it. Until the packet `s` it
now asks `unended_left` only (`spent`), and from there to `t` what it asked before (`ended_first_at`). `ended_took::lemma_took_unended`:
the ending unit began at an open connection, where nothing had to close and the client had closed nothing
(`refused_when::lemma_view_up`), the packet is the first act the unit added (`gone_first::lemma_run_first`), and what had to close a
prefix has to close the whole (`ended_arms::lemma_must_on`).

## Left, in the order found
- `spent`: `space_done`, `sealed` and the packet count are monotone and `dgrams_unspent` (proved) covers them at a live
  datagram; `untold` is not obviously monotone. Read, not proved.
- `uses_wake::closed_first` uses `unended_upto` too, with our close in the acts, which `lemma_unended` does not allow.
- The rest of `Wake` (docs/areas/cl-asleep23.md): an end by the client's close or reset or by TLS alone, a connection ending
  before our close, a client that moved. Not started.

## A route for `Wake` after the client's close
Read, not proved, and no code of it. No exact equation seems needed. `Wake` is owed against the *longest* period
(`due_at` takes `end_at(.., true)`), so an upper bound on the server's PTO does: `3 pto <= ended_for(.., true)`.
- The connection is Draining, `ended_arms::unended_left` holds until the packet, and the packet ends it (`closed_by_them`).
- Bound: with one path the PTO is `rtt_base` of the one estimate (`pto_one::lemma_pto_one`), which `gone_took::lemma_left` and
  `lemma_left_kept` tie to `kept_cut` of the frames taken; `longest_ptos` is no less (`uses_wake::lemma_longest_first`, `lemma_upto_high`).
  It has to join `gone_first::first_ended`, which `gone_lead` proves too, and `took_run::took_in`.
- Period: `gone_wake::lemma_run_held` asks every later view that sent no close to be no later than `t1`, which is for a close that
  may restart the period. A Draining connection sends none, so it needs its own run lemma.
- Then as `uses_took` for `Close`: the ending unit from `lemma_ends_unit`, and one more exclusion in `lives_asleep_rest`.

## A note on cost
A lemma call with one precondition missing did not report it here: the query ran to the cap (150%). `assume(false)` after each line
in turn found the call, and reading its `requires` found the line.

In these modules `hide` cost more than it saved: lemmas of three lines were at 70% to 94% of the cap with hides and under 60%
without. A `hide` must also come first in a body (`verus_builtin header` error otherwise).
