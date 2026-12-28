---
name: branch-handover
description: Use when a branch of this repo is about to be handed over for review and merge, or when deciding whether it is far enough to stop.
---

# Hand a branch over

Stop at a head that can land: three clauses proved and landed beat six half done. What is left goes in an open row of docs/carryovers.tsv.

1. Merge origin/phase-srv-int. Write the subject `Merge phase-X into phase-YOURS`: without `into`, carryovers.sh takes it for a merge into main and stops
   before its check of the rows. A pushed subject cannot be mended, and every branch that merges yours inherits it. After any merge, and before the push: `comm -23` of the ids of docs/carryovers.tsv on each side against yours is empty.
   A script that keeps both sides of a conflict matches the markers at the start of a line (`^=======$`): one that did not cut 161 rows, and
   was pushed. Two equal clauses that each side moved can both go: count the `ensures` of the fns in conflict on each side and in the result.
2. `scripts/prepush.sh -k CRATE..` over the crates you changed. Only rfc-quantity's digests may be red: say for each what changed.
   To stop a prepush, kill its whole tree and look again (`pgrep -fa 'rlimit-seeds|rust_verify|incr/'`): a seed run left over kept cargo's lock, and the next prepush
   stood still for 33 minutes with no line in its log.
   Without leave to run or rekey mutants it stops at its rekey step: run its other steps by hand, and say so. Run them once before the last
   proof is done: they find a generated file edited by hand, a critic lemma nobody calls and a close code that moved, and each costs a new run of the seeds.
3. `scripts/rlimit-seeds.sh CRATE 5`: nothing above 7,000,000. Split what is. A cloud session does not run shell whole on five seeds (skill
   cloud-engineer): changed modules and their users on seeds 0-4, the whole crate on seed 0; the batch's full check runs the rest.
   In a loop over crates write the exit code of each beside its name (`r=0; scripts/rlimit-seeds.sh $c 5 > $c.out 2>&1 || r=$?; echo "$c rc $r"`), and never
   judge by a `tail`: three red crates once read as green, the word "ok" being missing and nobody looking for it. `python3 -I tools/rlseeds.py CRATE --pin tools/verus-pin.txt
   --ceilings tools/rlimit-ceilings.txt target/rlimit-seeds/CRATE/seed-[0-4].json` judges a finished run again in a second.
4. ct-check (`scripts/ct-check.sh`) exits 0. ct-binary.sh is red on a machine whose objdump is not 2.47: not yours to fix.
   A new exec fn of a shipped crate that takes `Tracked<&mut Budget>` and is not generic needs a line in tools/ct-driver/expected-budget.txt (sorted by LC_ALL=C), also when nothing calls it; without one ct-check stops at "takes the Budget is no cost-root", after many minutes. The verdict takes seconds: `target/ct/front/release/ct-front costrel MIR.json OUT manifest-parsers.txt MANIFEST`, as the budget section of scripts/ct-check.sh calls it.
   A contract you changed on purpose may have a test that asserts the old one, and a branch you merged may bring such a test, or an unlisted fn, too: run `cargo test --no-fail-fast` and ct-check the hour you change it.
   prepush.sh's text gates read names, not types, and take a minute together: run them by hand (the `gate` lines) at every merge, not at the end. Each of
   these cost a new quic run on cl-owes3: conn_vocab.rs, unfold.rs, bridge.rs and conn_step.rs edited by hand (`sc_conn_view.py` writes them: change it, or the
   source); two spec fns of one name in two crates (`told`, `hs_quiet`: rfc-quantity calls it ambiguous); `p.flush()` where another type's `flush` allocates
   (write `SendStream::flush(&mut p)`); `use .. as` in a proof (ask_sites.py crashes with a KeyError); a critic lemma nobody calls and not named `*_rejects`.
5. MAX_UNCALLED and MAX_UNSHIPPED have not gone up.
6. A last commit whose body has, each on lines of its own:
   - `Ready: <sha that was checked>`
   - `Roadmap: <what was done>`
   - every requires added, and every ensures or spec that reads differently, with why
   - bugs fixed, with their RCA
   - what has not run
7. Push, and end your turn. The reviewer reads the branch once, at that head.

A reviewer sends a branch back most often for: a statement that lets a bad server through (skill theorem-clauses), a row closed for
half of its sentence, a secret copied by a move or a realloc, and a contract changed without a word in the last commit.
Before you write "no exec fn gained a requires", compare the signatures of the exec fns before and after each of your commits (not the merges) by a script: it takes seconds.

## Merge several branches into one batch
- Merge one branch at a time and get it through `scripts/dev.sh` on the modules that conflicted before the next. git's clean merges break too:
  two branches that each add a lemma of the same name in different places merge into a duplicate, and an import one side made private goes.
- After a merge, check each crate whole (`scripts/quick.sh CRATE`) before you say that it passes, not the modules whose files changed: a lemma in a
  file that no side touched breaks when a definition it reads has moved (quic's `ld_from`, shell's `critic::get::asked`, `sealed`), and dev.sh on
  the changed modules is green meanwhile.
- A merge can drop a conjunct or a line that both sides have. After you resolve, list each line that is in HEAD and in MERGE_HEAD more often
  than in the result, and account for each.
- A lemma that goes over the cap after a merge may be false now: a lost fact shows as `rlimit exceeded` as often as a failed assert. Compare its
  requires with the clause its callee has today before you split it. If they agree, take out its `hide`s first, then split.
- A fn that your side split off has the ensures of the day it was split. When the other side adds a clause to every fn (bytes asked), the pieces
  need it too, and what now runs after the call that had it charged (an Initial space dropped at the end) must fit the same sum.
- Read the output of a seed run (`rlreplay: seed N: .. 'unknown'`) as soon as its replays are over, not at its end: for each such seed the script starts Verus again on the whole crate, 45 minutes each for shell, and is
  stopped at two hours before it judges. Two runs of shell went that way with one lemma over the cap (`calm::lemma_calm_upto`, seeds 1 and 3), and `rlseeds.py` over the finished seeds showed a third.
- A background command stops after two hours: run `scripts/prepush.sh -k` for one crate at a time; the last run over all of them takes the passes
  from the cache.
- Two branches that each add a parameter to the same log spec (`got_run`: one the exact generation, the other a bound on it): keep both parameters.
  Each side's lemmas then still say what they said; do not derive one from the other.
- Two exact clauses can contradict where they meet (which refused packets a log leaves out, `qsg::logrx::lemma_enters_bad`): make the layer
  below say the fact that decides, not a weaker clause above.
- A clause that one side adds to a `Duty` arm (or any arm of a shared `match`) breaks the other side's critics on that arm, in files no conflict touched:
  `grep -rn 'Duty::Read' crates/shell/src/critic` and run each module it names. `critic::cut` was missed so on 2026-12-26, and three whole seeds were lost.
- An acceptance lemma that lists the conjuncts of `accounts_proved` conflicts at every merge: take one named bundle (`life_proved`).
- Look for fns over the budget first: `scripts/quick.sh CRATE` (seed 0), then five seeds. A fn that both sides added facts to is the one that goes over
  (`transmit_back`, `feed`): take out its `hide`s, then split it.
- The clause head of cl-recvfix was red in shell for two merge faults in files no conflict touched: `units_g` asserted all of `slot_sound` after a pump, where the merged
  `slot_sound` had gained `tokens_held`, and `gone_waited::lemma_waited_here`, two asserts in its module's shared process, ran out on seeds 1, 2 and 4 and not on 0. When one side strengthens a
  bundle, grep the other side's new asserts of it. When a seed run is long, read each seed's file as it comes: `target/rlimit-seeds/CRATE/seed-N.json`.
- A background script's two hours count from its start, waiting included: one that waited behind another was killed in the middle of its last seed. Start each run when the one before it ends.
- `scripts/dev.sh` compiles a slice: a name that two globs import clashes only in quick.sh, and a gate that follows names may read the wrong one (`cut_short` in master and in host.rs turned rfc-quantity red). `grep -rn "fn NAME"` before you
  name a spec fn of master/.
- The gates run by hand in five minutes (the `gate` lines of scripts/prepush.sh): run them before the seeds. carryovers.sh, requirements.sh need the whole history: `git fetch --unshallow`.
- Two clones never share a `target`: cargo took one's library for the other's tests.
- While `quick.sh` reads the tree, edit nothing in it. A second worktree (`git worktree add --detach`) for the long runs lets you go on in the first; 15 GB carry one whole-crate run and one dev.sh beside it, not three. Two whole-crate runs side by side were killed for memory, and their Z3 results had to be replayed one by one.
- Run textgate, check-quotes and duvet at the merge commit itself: a merge resolved green in Verus had lost three module pins and moved a quote under the wrong section.
- shell's five seeds in two background jobs, each inside its two hours: the Verus run of seed 0 with its logs kept (45 minutes), then the replays and the verdict (75 minutes), by the commands of the next entry. Passed so at 4e9cacc88.
- A container may restart in the middle of the long seed run of shell (about 33 minutes of Verus, then the replays), and `rlimit-seeds.sh` removes its logs as it is stopped. As soon as
  `target/rlimit-seeds/CRATE/logs.*/done` is there, keep them: `cp -al .../smt KEEP/smt`, `seed-0.json` and `seed-0.err` into `KEEP/out`, `done` into `KEEP`. Then
  `python3 -I tools/rlreplay.py --logs KEEP/smt --out KEEP/out --done KEEP/done --z3 Z3 --seeds 5` does the four seeds alone, and `tools/rlseeds.py` judges `KEEP/out/seed-[0-4].json`.
- Kept logs are large (shell 11 GB, quic 4, quictls 3) and the disk is a fixed allowance: look at `df -h .` before ct-check. On a full disk it says "the eval/interp tests failed" (rustc stopped, not a test).
  Where nothing may be deleted, `mv` the logs of a judged run to /dev/shm, but not beside a Verus run, which needs that memory.
- `rlreplay: ... Z3 exited -9` is the kernel short of memory (`dmesg | grep -i killed`), not a failing fn: something else ran beside quic's Verus. The script would answer with four whole Verus
  runs; the kept logs, replayed alone, take half an hour.
- Compile the whole crate with its ghost code before the seeds: in `crates/CRATE`, `cargo verus focus $(../../scripts/verus-features.sh CRATE) -- --no-verify --no-cheating`, five minutes for shell. Two seed runs of shell stopped at such an
  error (an argument more, a lemma no longer `pub`) in a file neither dev.sh's targets nor `cargo check` had read.
- A signature that one side changed and the other side calls merges clean and does not compile (`stash_ix` in shell's idled.rs). `quick.sh CRATE` says so within its first minutes: start it straight after the merge.
- Run the cheap gates (textgate, proof-callers, rfc-quantity, connview) every day, not at the end: this branch carried four red ones for days, each from a small edit. A clause of `conn_step` or a bridge file goes in through
  tools/sc_conn_view.py, never by hand in the generated file. A spec fn that an `allowed_*` reads needs a name no other spec fn has, or rfc-quantity refuses the reading.
- `scripts/gate-demos.sh` stops at its ct-binary section on a machine whose objdump prints another version line, and the ct-structure and taint demos after it never run. Cut that section from the script in a throwaway worktree
  (a copy beside it turns the gates-wired demo red), and say that it did not run.
- A line added above a closure in `crates/os/src/lib.rs` moves a pin of tools/ct-driver/expected-asks.txt, which names the closure by line.
- carryovers.sh reads tracked files only, so run it after `git add` and read its answer before the commit: a row once pushed can never go, a bad name included (the prefix `path-` made RFC 3986's path-absolute a row). `git add -A` takes scratch tests along; write those in a scratch directory.
- A merge can narrow a predicate that your clause names (`asked_path` became "asked, and not answered"): your clause got stronger unseen, and its proof stops at the lemma that gave the old one. Ask which reading your clause meant, and name that
  (`asked_ever`), before you mend the proof. The other way round, a case that your side has shown impossible (the clock at its last value) may live on in the other side's lemmas: close it there with your fact.
- Read the result of the dev run before you commit what it checked: a commit and its check in one command line pushed a lemma that failed.
- One side splits a lemma's body into a helper, the other adds an `ensures` to the lemma: it merges clean, and the helper hands over too little (`quictls::cids::lemma_accept_from` had no `hs_path`; red on every
  seed). After a merge, run dev.sh on each lemma you split whose `requires` or `ensures` the other side changed. And run the small crates' seeds before shell's: this one showed only after shell's 80 minutes.
- Two branches that mend one bug, one in the clause and one in a spec fn it calls, merge clean and mend it twice (`pow2(pto_count)` in `idle_at` and in `kept_for`). A bound that got too wide fails no proof. After a
  merge read `git diff MERGE_HEAD -- crates/shell/src/master*` and the same against your own side, whole; and give each bound a critic from both sides.
- A fresh cloud clone is shallow and has no local `main`: `git fetch --unshallow origin` and `git branch main origin/main`, or carryovers.sh and requirements.sh are red for that alone.
- Run a new regression test on the commit before the fix too (a detached worktree with its own `CARGO_TARGET_DIR`): red there, for the reason you say, is the evidence the RCA wants. In crates/shell/tests/respond_g.rs the client
  sends nothing twice, and `handshake` returns with its Finished unsent: send that first, or a datagram the test has the server drop takes it along, and the server looks at fault.
- A constant of a lower crate that you change (quic's MAX_PATHS) reaches every crate above it: run `scripts/quick.sh shell` before the push, not only the crate you edited. cl-interop pushed the constant with quic proved whole, and shell was red for
  eight commits, until its seed run. `cargo test` and the cheap gates were green all the while.
- Two whole-crate Verus runs fill 15 GB (shell's Verus 6.6 GB, quic's 5 to 7): a `cargo test --workspace` beside them and the kernel kills one, which reads as "Verus failed" with an empty `seed-0.json` and no `error:` in `seed-0.err`. `dmesg | grep -i killed`
  says so. Once a run's `seed-0.json` is there, only small replays are left: start the next crate then.
- A lemma that costs 14% in `dev.sh` and 101% (quic `streams::lemma_gc`), or 3% and fails (quictls `lemma_fed_next`), in the merged crate has nothing to split: it pays for its module's shared process. `spinoff_prover` on it.
- Both sides may split the same long fn, each under its own name (`restale_cids` and `settle_new_cid`, `walk_stale` and `rewrite_first`): keep one, with the ensures of both, and the wider ask bound if one side's code asks more.
- A lemma in a file that no side touched, and that calls nothing changed, can go red by the new order of the crate alone (shell's `outs::lemma_sent_new`: green on phase-srv-int, red merged, green under `spinoff_prover`).
  Write out the step it left to the solver (the case that the range is empty, the witness of the `exists`) rather than pin it; and as no list of users finds such a one, only the whole crate does.
