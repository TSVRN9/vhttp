# cl-recpaths: loss recovery's acts of a client that does not stay at one address (row mm-rec-paths)

Base: phase-cl-acts2. What is left of the premise `acts_allowed` for such a client is named in crates/shell/src/act_ok.rs
(`verdict_left`, `order_left`, `window_left` where `!stays`). Each step below takes one conjunct out of them.

## The invariant (crates/shell/src/paths_home.rs)

- `path_told(a, s, q, to)`: recovery's path `q` to address `to` has `rtt`, `cc` (the window part) and `flight_bytes` of the acts.
- `paths_told(a, s, m)`: that for every path in the slot's table `m`; an address with no path has nothing (`path_unmet`).
- Shared by all paths, proved already of every open connection: `pto_count` and the discarded spaces (`home_tally::lemma_home_tally`),
  `judged_run::judged_at` (`all_judged`, `decided::agrees`: what is decided, counted and waiting).
- `pto_at`, `fate` and `lost_ok` read the current path; that it is quic's active path is row mm-path-act (session pathact).

## Lemmas: signatures

Each `_end` lemma is over the whole lives of a run (`exact::lives_are`, `ls`), with the premises of `fits_run::lemma_fits_end` but
`one_address`, and `0 <= j < ls.len()`. Each also has a form at a view (`k`, `c`), for the waits of `uses_rest`.

| Step | Lemma | Ensures, of `whole(run, units, ls)[j]` | Takes out of | Needs `paths_told` |
|---|---|---|---|---|
| 1 | `paths_burst::lemma_burst_end` | `burst_fits` | `window_left` | no |
| 2 | `paths_kept::lemma_kept_end` | `lost_counted` | `window_left` | no |
| 3 | `paths_counted::lemma_counted_end` | `counts_right` | `verdict_left` (`Counted` that does not grow) | no |
| 4 | `paths_rtt::lemma_paths_told` | `paths_told` at each view of an open slot | nothing alone | is it |
| 5 | settled, `Acked`, `Lost` | `rulings` over several paths | `order_left`, `verdict_left` | yes |
| 6 | `Pto`, `Persist` | `pto_due`, `lasts_anew`, `probes_let` | `verdict_left` | yes |
| 7 | the window | `flight + ps <= cwnd` on the path, `grows_met` | `window_left`, `verdict_left` | yes |
| 8 | where it goes | `to == current_path` or probing | `window_left` | row mm-path-act |

## Done

- Step 1 (`paths_burst::lemma_burst_end`): `burst_fits` of every life, in `act_ok::life_had`. `window_left` of a client that does not stay
  asks nothing of the burst limit. No server fix was needed.
- Step 2 (`paths_kept::lemma_kept_end`): `lost_counted` of every life. Of a client that does not stay, `window_left` asks that the losses
  are counted only of a datagram that may take of the records kept for probes (`takes_reserve`); of any other, `persists_counted`
  (mm-persist-all, as of a client that stays) is enough.
- Steps 1 and 2 are handed over (`Ready:` commits of this branch).
- Left of step 2: whether the `takes_reserve` escape can go. Recovery's gate blocks every non-probe packet while a lost record waits, so of
  a connection still open after the transmit it should hold without it (not proved). A transmit that ends the connection drops that unit's
  recovery acts (`put_all`): a `Counted` before a HANDSHAKE_DONE or path datagram of it would be missing from the life. No such history was
  built or checked; it would be a gap in how the acts are recorded, not a server bug.

## Where the server and the statement differ with several paths (found reading; to fix before step 4)

- M1: `master::validated` takes a PATH_RESPONSE to any PATH_CHALLENGE sent to the address since its path was last forgotten
  (RFC 9000 §8.2.3: "the data that was sent in a previous PATH_CHALLENGE frame"); quic takes only the one it still holds
  (`path::answers`). Since cl-earlier no challenge is replaced while it runs, so what is left is the answer to a challenge whose
  time was over (§8.2.4; docs/rca/2026-12-26-earlier-challenge-forgotten.md, "Still passed over"). Such an answer resets `rtt` and
  `cc` in the acts and not in quic, so step 4 cannot be proved of that life. The statement is not to be narrowed: the server has to
  know the data of abandoned challenges. cl-pathact's fix of small path datagrams (2026-12-28-late-path-response) is another matter.
- M3 (suspected): quic notes a path as last validated on every accepted response (`path.rs`, `fallback_target`);
  `master::last_valid` takes newly validated addresses only.
