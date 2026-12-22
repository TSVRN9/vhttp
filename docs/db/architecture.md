# Database architecture

An embedded transactional key-value database, crash-safe and serializable, with a SQL subset on top, verified end to end
in Verus. This file is the plan of record; the premises are in `TRUSTED.md` beside it.

## Rules

- Crates live in `db/<dir>` (workspace members `crates/*` and `db/*`), never in `crates/`: the server's gates list that
  directory exactly.
- No escape hatch anywhere. The OS is reached through one trait, `dbspec::disk::Disk`, whose contract is the premise; its
  implementation is the one plain-Rust crate, `dbos` (as `crates/os` is for the server).
- `db/verify.sh [dir..]` is the gate: rlimit 4, 5 Z3 seeds, every fn under 8,000,000, no escape hatch, tests.
  `SEEDS=1 db/verify.sh spec` while working.

## Layers

| dir | crate | what it is | sees below | offers above |
|---|---|---|---|---|
| `db/spec` | `dbspec` | byte strings and their order, the disk premise, the seam traits; no layer's code | | |
| `db/disk` | `dbdisk` | atomic multi-page commit and recovery | `Disk` | `PageStore` |
| `db/btree` | `dbtree` | B+tree on pages: ordered map, page allocation | `PageStore` | `Kv` |
| `db/txn` | `dbtxn` | many open transactions, serializable | `Kv` | `KvTxn`, commit |
| `db/query` | `dbquery` | SQL subset: parse, plan, execute, rows as key-value pairs | `KvTxn` | statements |
| `db/kvdb` | `kvdb` | the composition and the end-to-end theorem | all | the database |
| `db/os` | `dbos` | plain Rust: `Disk` on a file | libc/std | `Disk` |

Each layer is proved against the trait below it, so each can be built and verified alone; `kvdb` instantiates them.
The exact signatures are `db/spec/src/{bytes,disk,seams}.rs`; they win over any prose here.
