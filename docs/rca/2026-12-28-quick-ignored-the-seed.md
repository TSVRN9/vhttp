# Seed runs that were all seed 0 (2026-12-28)

- **Defect**: `scripts/quick.sh` passed `smt.random_seed=0` whatever `SEED` was, while `scripts/dev.sh` takes `SEED`. Sessions ran
  `SEED=1..4 scripts/quick.sh` and reported five seeds; they had seed 0 five times. Found by cl-close-resets: a lemma at 9.2M on another seed.
- **How it escaped**: an unknown environment variable is silent, and a cached run answers at once, which looked like speed. The full check
  (`scripts/rlimit-seeds.sh`) sets the seed itself, so what reaches `main` was measured on five.
- **Class**: a setting one script honours and its neighbour drops. `quick.sh` takes `SEED` now, with the meaning it has in `dev.sh`.
