# cl-joinlives: six accepted branches joined

Base origin/main 73abe3cd5. Joined: newid5 d9a55799b, asleep12 074611067, asleep13 60829cf74, asleep14 6277de602, lotfloor 2b95fb1cb,
lotmoved eb810b2f3. Each merge commit says what main's side needed. Checked at 86f3125ad.

## For the merge
- `proof-callers` is RED: tools/proof-uncalled.txt has 115 lines, MAX_UNCALLED is 84. The asleep branches carry the excess themselves (109 lines at
  6277de602); MAX_UNCALLED was left alone.
- origin/main moved on while this was done and is not merged. Its 084130ea6 splits `lemma_dgram_run` too; here only `lemma_unit_stands` is taken from it.

## Contracts added or read differently
- `one_clock(h)` required by gone_paths::lemma_paths_else/paths_kept and gone_paths_took::lemma_paths_took/lemma_any_one; `same_life` by
  paths_else/any_else (their callees ask it).
- quic conn::cids::leave_active, frame_agree and others ensure more; paths_resp::lemma_cut_valid's ensures reads main's answered_in.
- paths_wide removed: lemma_paths_wide had no caller and its claim does not follow from main's rule that only a recent answer counts.
- asleep12: shut_silent::lemma_over_still's retire arm asks !unretired; gone_told::lemma_logs_gone's ensures.
- asleep14: uses_held::lemma_view_short requires less.
- lotfloor: the settling split replaced, home_excepted::lemma_counted_upto removed, Dg::first/runs renamed head_acts/turn_runs (commit 26d544d4d
  lists the statements).
- order::early_transmit excepts the transmit that follows the Told of its slot (a told connection drains and evicts nothing); lemma_kept_push,
  lemma_kept_view and critic::order::lemma_late_timer_rejects ask the same. The units under datagram_unit and tell_after ensure order::kept.
- ld_persist::theorem_persistent ensures more (o.3 == lot_lo + next for space < 2 or q != 0).
- paths_lasting::counted_at takes the path; lemma_tab_step_lasting (no caller) requires is_counted up to next.
- sc_conn_view.py: redraw_at == v_at_once(now) (newid5 had edited the generated files by hand).
- No exec fn gained a requires that this branch wrote (the merged branches' own contracts are as reviewed).

## Bugs
None found in the server; no RCA added by the joins.

## What ran, and what did not
- Every changed module of quic, quictls and shell on seeds 0-4, the fns over 8,000,000 split as they showed; the split modules again on 0-3 at the
  end. Runs were by module batches. No crate was run whole: rlimit-seeds is the integrator's.
- cargo test --workspace: 1188 passed. Cheap gates green but proof-callers.
- Not run: ct-check, ct-binary, mutants (PTOL-M4 re-keyed and applies, not run), interop, gate-demos.
