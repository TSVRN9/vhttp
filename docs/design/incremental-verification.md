# Incremental verification

A change to one fn should cost the checking of what it can affect. This serves the development loop and the batch gates.
`scripts/verify.sh`, the run of record, never uses it (it refuses to start with `VERUS_Z3_PATH` set), and nothing in
`TRUSTED.md` rests on it.

## Where the time goes

One whole-crate run of each of the 12 crates (`cargo verus focus`, `--rlimit 4`, seed 0), 2026-12-22, 4 cores, two crates at a time:
2,840 CPU s, of which Z3 about 2,240 s (Verus's own `smt` total; wall time per query, so a little high under load). Seeds 1 to 4 replay
seed 0's text (`tools/rlreplay.py`) and are Z3 only, so of a five-seed run about 95% is Z3.

| Crate | CPU s | Z3 s | checks | Z3 processes | SMT text, MB |
|---|---|---|---|---|---|
| quic | 1,075 | 643 | 4,376 | 1,100 | 870 |
| ctmir | 370 | 405 | 2,661 | 104 | 205 |
| tls | 281 | 414 | 981 | 112 | 73 |
| h3 | 240 | 249 | 1,486 | 220 | 148 |
| quictls | 235 | 173 | 332 | 136 | 176 |
| crypto | 219 | 78 | 1,981 | 164 | 55 |
| shell | 198 | 182 | 315 | 68 | 79 |
| loader | 77 | 42 | 524 | 119 | 65 |
| ctcore | 55 | 43 | 825 | 33 | 38 |
| byteq, wire, textgate | 90 | 10 | 374 | 48 | 12 |

The time is spread: of 12,015 fns, the slowest 10 hold 4% of Z3's time, 100 hold 24%, 1,000 hold 70%. The heaviest modules are
`tls::hs_exec` (135 s), `ctmir::sem_sanity` (83 s), `tls::flight_s` (77 s) and `tls::ch_machine` (56 s).

**The shell's queries are slow for their size, not their proof** (2026-12-23). A million rlimit takes about 2 s of Z3 in shell and 0.5 s in quic, both under load. The query of
`shell::ended::lemma_unit_ends` is 1.7 MB: 617 KB of quic's connection and h3-server specs, 323 KB of vstd, 237 KB of the shell's own. Taking
axioms out in chunks while it stays provable leaves a tenth of the 2,890 asserts and takes it from 5.2M to 1.4M rlimit and from about 10 s to 1.4 s.
No axiom alone is dear: the largest gain of removing a single one was 0.7M. So the lever is what a lemma's types and specs reach: a lemma over the part of
the state it needs, not over the server's whole view. Not done: it reshapes the shell's specs.

## Replay by exact text (`tools/incr/z3.py`)

Verus talks to Z3 as text on a pipe: one process per module, plus one per spun-off fn, bit-vector or nonlinear query.
`tools/incr/incr.sh CMD` runs CMD with `VERUS_Z3_PATH` set to a stand-in. It hashes the text as it arrives; at each question the key is the
sha256 of the Z3 binary's and its libraries' contents, the arguments, and every byte sent to that process so far. A key that has a recorded answer
gets it. At the first that has none, the real Z3 is started, is sent all of it from the start, must give the recorded answers again up to there,
and answers the rest itself.

Why that is safe for these loops:

- Verus itself runs in full each time, on the real source: types, modes, termination, triggers, `--no-cheating`, and
  the text of every query. What a change can affect, it affects by changing that text.
- What is replayed is what this Z3 said to this very text. The seed and the rlimit are lines of the text, so they are in the key.
- Only `unsat` (with its statistics) is recorded. A failure is always Z3's own, with its diagnostics.
- The rlimit counts are the recorded ones, so the caps judge the same numbers.
- Verus's own version is not in the key and need not be: another Verus runs its own front end, and only text it writes identically is answered.
- A replayed answer that Z3 does not give again fails the run (`the cache was wrong`), and is dropped.

What it does not show: that a second run of Z3 on the same text would pass again. Nor does any single run.
`tools/incr/selftest.sh` holds it to this with the pinned Verus on two small crates; `prepush.sh` runs it.

### Is the text a function of the source?

| Change | Checks sent again |
|---|---|
| none; another checkout path | none |
| a comment changed; lines inserted above | none (spans are comments of the log, not sent) |
| a proof body in `byteq::arena` | the rest of that process, 12 of byteq's 203; none of wire's |
| an ensures added to a byteq fn that wire does not reach | 18 of byteq's; none of wire's |
| one module (`--verify-only-module`) against the whole crate | none: the module's text is the same, so what `quick.sh CRATE/MOD` proved, the seed gate's seed 0 does not ask again |

One thing leaked in: Verus's enum macro writes accessors in the order of a `HashMap` with random keys, which gave one h3 source
different text for 282 of 1,486 checks. The key does not leave it out (another order is another query, and may take Z3 another path).
Instead `tools/incr/fixhash.c`, preloaded by `incr.sh`, gives std the same hash keys in each run. Adding or removing an enum may still
reorder the enums after it in that crate. `docs/rca/2026-11-16-smt-order-fragility.md`, incident 15.

### On real batches

Whole-batch merges, old text against new (Z3 replaced by a stub that answers nothing, so only the text is compared):

| Merge | Crates it touched | Checks replayed |
|---|---|---|
| 07486b9d (45 files, byteq's among them) | all but ctcore, ctmir | 9,258 of 10,208 (91%): byteq 143 of 203, h3 949 of 1,486, tls 849 of 981, quic 4,161 of 4,336, quictls 274 of 320, crypto, loader, wire and shell all |
| 4c6b2e5d (66 files, 45 of them quic's) | quic (measured), quictls, shell | 2,718 of quic's 4,376 (62%) |

A weaker key per check (its context only, not the queries before it in the process) replayed no check more in either, so the exact key stays.
It also covers the seeds: a fn whose text is unchanged is answered under all five.

## Which modules a change reaches (`tools/incr/affected.py`)

With Z3 replayed, the front end is what is left: quic alone takes about 355 CPU s, some 2 s for each of its modules, to write
text of which nearly all is known. A crate's `.vir` file cannot say what changed: it differs between two builds of one source (spans, order).
So `affected.py` reads the sources. A module's queries come from its own text and from the declarations it reaches; the body of an exec or proof fn is read by
no other module. It drops comments and those bodies, compares each declaration with the base commit's, and follows names: a declaration that mentions a
changed one is changed, a module that mentions one is reached. A method name that several types have counts only where its type is named or a field
of that type is called on; a changed `view` or type invariant stands for its type, since users write `x@`.

| Merge | Modules whose text really changed | Named | Missed |
|---|---|---|---|
| 07486b9d, 8 crates, 357 modules | 21 | 22 | 0 |
| 4c6b2e5d, quic, 170 modules | 76 | 170 | 0 |

So it is worth most for small changes. Above 2 in 5 of a crate's modules, the crate is run whole. A reviewer changed 2,165 declarations and bodies of the real sources one
at a time against the first version: the edited module was always named, a body change named no other module (but for one written in the same file), and the misses
were methods of traits with a bound, views, invariants and calls through fields, since closed (cases in `tools/incr/selftest.sh`).

It is a guess on names, so it may miss a module. That is allowed for `ready.sh` only: the batch gate runs every crate whole.

## Which crates a change reaches (`tools/incr/cratekey.py`)

The same reading without the guess: `cratekey.py ROOT CRATE..` prints a key of all that a whole-crate run reads, the crate's own tokens and every declaration of
the crates below it, plus manifests, lock file, pins and feature table. A crate that passed under a key need not run again under it, front end included.
`prepush.sh` and `ready.sh` remember passes by it. The batch gate does not use it, unless the coordinator decides so.
Over 13 merges into the stage it asked for 55 of 156 crate runs (12 crates each time). One of them, 80ba02a1, changed only comments in h3: h3 and quic keep their keys.

## Three speeds

| | Runs | Cost |
|---|---|---|
| development | `scripts/quick.sh CRATE/MOD` through the cache | seconds to a minute |
| before a `Ready:` line | `scripts/ready.sh`: reached modules under seed 0, seeds 1 to 4 for the Z3 texts that hold a fn of 4,000,000 rlimit or more (`tools/incr/dear.py`), the build, the tests, the cheap gates, side by side | 143 s for a change to one shell module on a cold cache |
| batch | every gate, five seeds, through the cache; `verify.sh` without it | the rest |

Tests run at `opt-level = 1` (`[profile.test]`, overflow checks and debug assertions still on): quictls's took 170 s, now 12 s, at the same compile time.

Not taken: `-V spinoff-all` (a finer unit of replay, but twice the front end: 112 against 53 CPU s on h3). Taken: tcmalloc under every run (18% less CPU in h3's front end).
