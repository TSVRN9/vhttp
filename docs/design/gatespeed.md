# Making the merge verification faster (cl-gatespeed)

Status: work in progress. Numbers here are measured; what is only estimated says so.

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
