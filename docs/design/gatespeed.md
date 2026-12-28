# Making the merge verification faster (cl-gatespeed)

Status: the two changes below are handed over. Numbers here are measured; what is only estimated says so.

The merge gate runs `scripts/verify.sh` (every crate once under seed 0, h3 under five seeds, ct-check, tests, interop) and then
`scripts/rlimit-seeds.sh CRATE 5` per crate. On the owner's laptop (30 GB): 37 min and, for shell alone, 38 min.

## Profile (2026-12-27, 4 cores, 15 GB, cold, one seed, one crate at a time)

`cargo verus focus -- --rlimit 4 --no-cheating --output-json --time-expanded` of each crate at `origin/phase-srv-int` (22cd726f6).
Seconds. `verify`, `air`, `smt` and `other` are CPU seconds summed over Verus's threads (3 on 4 cores); `other` is `verify - air - smt`.

| Crate | wall | CPU | rustc and VIR before verification (wall) | verify | air | smt (Z3) | other |
|---|---|---|---|---|---|---|---|
| quic | 943 | 2249 | 41 (rustc) + 44 (VIR) | 2449 | 234 | 716 | 1498 |
| quictls | 468 | 1353 | 16 | 1297 | 191 | 688 | 418 |
| shell | over 1418 (killed, see below) | over 4018 | | | | | |
| ctmir | 124 | 298 | | 261 | 25 | 185 | 50 |
| h3 | 76 | 183 | 13 | 162 | 23 | 88 | 50 |
| tls | 64 | 168 | | 156 | 13 | 122 | 19 |
| crypto | 55 | 141 | | 131 | 9 | 41 | 80 |
| wire, ctcore, loader, byteq, textgate | 41, 21, 18, 7, 4 | 53, 35, 41, 10, 6 | | | | | |

The shell run was killed for memory (8.5 GB resident) by another run started beside it; it is being run again alone.

### Where quic's and quictls's time goes: a Z3 process per `spinoff_prover` fn

quic has 1,343 fns with `#[verifier::spinoff_prover]`, quictls 855, shell 2,520. Each starts its own Z3, and Verus writes and Z3 reads the
whole context again for it. That time is in no `air` or `smt` column: it is the `other` column.

Two generated modules of quic, each run alone (`--verify-only-module`, `--no-lifetime`), with the attribute and with every one of
them taken out:

| Module | fns | verify CPU before | after | air before / after | smt before / after |
|---|---|---|---|---|---|
| `api_spec::conn_vocab::unfold` | 154 | 90.4 | 2.3 | 18.2 / 0.5 | 1.2 / 1.1 |
| `conn::bridge` | 175 | 117.8 | 11.7 | 19.1 / 1.8 | 8.6 / 8.8 |

So a spun-off fn costs about 0.6 s of CPU in quic before Z3 has checked anything. All proofs passed without the attribute (seed 0 only so far).
Taking the attribute out changes no statement: only how the queries are dealt to Z3 processes. It can change a proof's rlimit and
its steadiness over seeds, so every crate touched needs all five seeds.

Fns by their rlimit in the baseline (matched to the source by name, so approximate):

| Crate | spun off | under 100k | 100k to 500k | 500k to 1M | 1M to 3M | 3M and more |
|---|---|---|---|---|---|---|
| quic | 1343 | 499 | 358 | 132 | 245 | 109 |
| quictls | 855 | 120 | 316 | 155 | 175 | 89 |
| crypto | 100 | 44 | 35 | 4 | 14 | 3 |

A cheap fn has no use for a solver of its own. Not yet measured: the gain on a whole crate, on shell, and on the seed replays
(each replayed process parses its context too).

### The floor under one crate run

One module of quic alone still takes about 62 s wall (rustc 22 s, VIR 40 s): Verus loads the whole crate before it verifies anything.
No cache of Z3 answers removes that; only skipping the crate (an unchanged `tools/incr/cratekey.py` key) or a smaller crate does.

## Changes

### One run for the merge's two gates (landed here)

`VERIFY_SEEDS=5 scripts/verify.sh` runs `scripts/rlimit-seeds.sh CRATE 5` for every crate inside the rlimit gate and judges its seed-0
run as the rlimit gate did. Before, a merge ran every crate under seed 0 in `verify.sh` and again as seed 0 of the seed gate, and h3's
five seeds twice. What is checked is unchanged (the seed gate's seed 0 passes the same flags; Z3's default seed is 0); it misses nothing.
Saved, by this machine's one-seed times: one seed-0 run of each of the 12 crates (over 55 min here) and h3's second five-seed run.
Without `VERIFY_SEEDS`, `verify.sh` does what it did. Tried on textgate and byteq (`rlimit-seeds.sh`, then `rl.py --gate` on its
`seed-0.json`); not run end to end.

### Cheap fns share their module's solver (quictls, quic and shell landed)

`#[verifier::spinoff_prover]` is dropped from fns under 500k rlimit in the baseline; a file that then failed a proof, or in which a fn
got dear (over 5M, or over 3M and 1.3 times its old cost), keeps what it had. No statement, body or limit changes, so nothing is
proved less: only which Z3 process gets which query. quictls: 447 attributes dropped less the reverted files' (407 lines in the diff),
all five seeds pass, max `qsg::QuicServerG::tls_step` 7,304,333 (baseline seed 0: 7,218,042). One-seed wall here 468 s before, 384 s after.
A new fn should be spun off only if it needs it: a heavy proof, or one that fails beside its neighbours.

quic and shell the same way, the generator `tools/sc_conn_view.py` with them (it spins off only its four dear lemmas); `quic::tp` keeps
`lemma_tp_err_allowed_from`'s, a reading `rfc_quantity.py` pins. All five seeds pass:

| Crate | one seed, wall before / after | five seeds, wall after | max rlimit over five seeds |
|---|---|---|---|
| quic | 943 / 541 s | 1298 s | 7,803,376 `Connection::on_gated_one_b` |
| quictls | 468 / 384 s | | 7,304,333 `QuicServerG::tls_step` |
| shell | 2023 / 1380 s | 3954 s | 6,897,758 `UnitsG::finish` |

This conflicts with open branches only where they edit the attribute's own line or a neighbour of it.

After merging `phase-srv-int` (6483048ca), seed 0, one crate at a time: quic 681 s (max `Connection::rewrite_stale` 7,524,521),
quictls 465 s (6,729,264), shell 1645 s (`critic::rests::lemma_waited_unechoed_rejects` 7,327,695). The merged code is larger than the
baseline's, so these are not comparable with the table above.

shell's five seeds (`rlimit-seeds.sh shell 5`), same machine, before at 22cd726f6 and after on the same base: 4451 s and 3954 s, 11% less
(max 6,897,758 `UnitsG::finish` both times). Much less than the one-seed gain: seeds 1 to 4 are Z3 alone, on queries the change hardly
shortens. What a merge spends on shell, put together from these measured parts: before, one seed in `verify.sh` and five more
(2023 + 4451 = 6474 s); with `VERIFY_SEEDS=5`, five (3954 s): 1.6x.

Not measured: the laptop's times; `VERIFY_SEEDS=5` end to end; other crates' five seeds before the change.

## What is left, and how far this goes

### Not 100x

A merge that changed a crate's text must run that crate's front end and put its new queries to Z3. One module of quic alone takes about 62 s
of wall before and beside its queries, and shell as a whole is minutes of front end. A merge of 75 minutes would have to end in 45 s.
Only a merge that changed nothing a run reads can be that fast (a skip by `tools/incr/cratekey.py`'s key). The changes above are about
1.6x on shell's part of a merge, on one machine. More machines can give more, as below; that is an estimate, not a measurement.

### Shards by module across machines (plan, not built)

`cargo verus focus -- --verify-only-module A --verify-only-module B ..` sends Z3 the text the whole run sends for A and B
(docs/design/incremental-verification.md), under any seed. So a crate's gate can be cut into K sets of modules, each run with its five
seeds on its own machine, and the rows of all K judged by `tools/rlseeds.py` as one run. What it needs:

- the module list from the sources, which `scripts/textgate.sh` already pins, and a check that the K sets are exactly that list: a module
  left out would be unverified and nothing else would say so;
- one shard that runs without `--no-lifetime`, for the borrow check;
- a way for the merge to start K cloud sessions and collect their JSON (a branch each), which is the coordinator's to decide.

Estimate from this machine's numbers, K = 8 machines of 4 cores: shell's five seeds in about 10 minutes instead of 66. The floor is the
front end of one shard, and the longest module (`server`, about 100 CPU s per seed).

### The crate split of shell (cl-split, done)

The earlier refusal here (by modules, `server`, `units_g` and the run proofs are one knot of specs) holds for modules, not for items:
of shell's 8,890 items the largest reference cycle has 5. So the cut moves 84 constants, spec fns and small lemmas down by name
and whole files otherwise. No statement changes. `tools/shell_split.py critic|model` replays it on a branch that has not merged it.

| Crate | holds | share of the old shell's verify CPU | read by |
|---|---|---|---|
| shellmodel | the statement, the master theorem, its lemmas | 75.6% | shell, shellcritic |
| shell | server, units, units_g, the syscall glue; re-exports shellmodel | 9.2% | os |
| shellcritic | critic, second_pass | 15.2% | nothing |

Shares are from one seed-0 run of the whole old crate (1900 s wall, 6,629 verified, 4 cores).

What a skip by `tools/incr/cratekey.py` saves: a change of exec or proof bodies, or of anything in shell or shellcritic, re-verifies
its own crate; a change of a declaration in shellmodel re-verifies all three. Over the 283 commits before the split that changed shell's
tokens, 68% changed such a declaration, 21% were in the critic alone, 6% in the top alone: on average 76% of the CPU would have run
again. That counts whole commits; a single edit of a proof body does better. `scripts/verify.sh` skips nothing, so a merge is not faster
by this, except as the crates' seed runs can go to three machines.

A spec fn that no item of its own crate mentions is not exported to a dependent (`lasts` had to move to the critic, its one reader).
A lemma can need its own solver in its new crate (`critic::get::state::lemma_tls`), and four were over 8,000,000 there until fixed. The
script does not make those proof edits: on a branch that replays it, take them from the split's commits or see what
`tools/rl.py --gate` names.

### Other things tried or seen

- `crypto` without its cheap attributes got slower (132 to 207 CPU s of verify, `ecdsa` 7 to 55 s) and broke
  `ecdsa::lemma_mont_consts_n`: left as it was. `h3`, `tls`, `ctmir` and `loader` were not tried (each under 2.5 minutes).
- A merge of others' work can push a fn over its cap in a shared solver that was well under it before:
  `roads::lemma_road_all`, 242k to 12M, after `phase-srv-int` changed what its module reads. It is spun off again. Expect this: give
  such a fn its own solver, or split it.
- Verus uses 3 threads on 4 cores (`--num-threads`); not measured with 4.
