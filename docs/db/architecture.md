# Database architecture

An embedded transactional key-value database, crash-safe and serializable, with a SQL subset on top, verified end to end
in Verus. This file is the plan of record; the premises are in `TRUSTED.md` beside it.

## Rules

- Crates live in `db/<dir>` (workspace members `crates/*` and `db/*`), never in `crates/`: the server's gates list that
  directory exactly.
- No escape hatch anywhere, and no `exec_allows_no_decreases_clause`: the crash argument needs every call to terminate.
  The OS is reached through one trait, `dbspec::disk::Disk`, whose contract is the premise; its implementation is the
  one plain-Rust crate, `dbos` (as `crates/os` is for the server).
- `db/verify.sh [dir..]` is the gate: rlimit 4, 5 Z3 seeds, every fn under 8,000,000, no escape hatch, tests.
  `SEEDS=1 db/verify.sh spec` while working.
- `db/spec` is changed only by the lead session. A layer that needs another seam says so in `docs/db/<layer>/interface.md`.

## Layers

| dir | crate | what it is | sees below | offers above |
|---|---|---|---|---|
| `db/spec` | `dbspec` | byte strings and their order, the disk premise, the seam traits, serializability; no layer's code | | |
| `db/disk` | `dbdisk` | atomic multi-page commit and recovery | `Disk` | `PageStore` |
| `db/btree` | `dbtree` | B+tree on pages: ordered map, page allocation | `PageStore` | `Kv` |
| `db/txn` | `dbtxn` | many open transactions, serializable | `Kv` | `KvTxn`, commit |
| `db/query` | `dbquery` | SQL subset: parse, execute, rows as key-value pairs | `KvTxn` | statements |
| `db/kvdb` | `kvdb` | the composition and the end-to-end theorem | all | the database |
| `db/os` | `dbos` | plain Rust: `Disk` on a file; a simulated disk that crashes as badly as the premise allows | std | `Disk` |

Each layer is proved against the trait below it, so each can be built and verified alone; `kvdb` instantiates them.
The exact signatures are `db/spec/src/{bytes,disk,seams,serial}.rs`; they win over any prose here.

### How crash safety crosses the layers

`Disk::trace()` is the ghost list of every state the file has been in; `crash_image(state, img)` says which contents a
crash there can leave. Each layer has a recovery function (a spec fn from what is below to `Option` of its own state,
`None` = unreadable), and its `hist()` is the trace seen through it: for each moment, the set of states a crash then
recovers to. Two predicates say everything:

- `durable(h, s)`: a crash now recovers `s`. It is the invariant of every layer between calls.
- `atomic(h0, h1, old, new)`: every moment added between `h0` and `h1` recovers `old` or `new`. It is the
  postcondition of every mutating call.

Only `dbdisk` reasons about crash images. Every layer above reads its state out of the one below with one spec fn `f`,
sets `hist() == lift(lower.hist(), f)`, and gets both predicates from `dbspec::lift::{lemma_lift_durable,
lemma_lift_atomic}`; `lemma_lift_history` turns the tower back into one recovery function on raw blocks.

This is the GoTxn/Perennial split (a journal gives atomic multi-block writes, everything above is sequential code). The
alternative, PoWER (a precondition on each write that its crash states are permitted), checks the same fact at each write
but needs a permission token in every signature, and whoever mints the token at the top is then trusted. The trace puts the
statement in the public `ensures`, where a reader can check it; its price is the termination argument in `TRUSTED.md`.

### Design decisions

1. **Crash damage is a whole block of anything.** Weakest usable premise (`TRUSTED.md`). A commit point must therefore
   tolerate garbage in the block being written: the commit block carries one bit, so whatever a torn write leaves
   reads as either the old or the new choice. No checksum is trusted, so no collision premise is needed.
2. **Single writer, whole-batch commit.** The disk sees one atomic batch per transaction, as in SQLite and LMDB.
   Concurrency is above it, in `dbtxn`; group commit can later merge batches without changing a seam.
3. **Optimistic transactions, validated at commit, serial order = commit order**, which is strict serializability and
   needs no lock manager or deadlock argument. `Conflict` is allowed only when something was committed since `begin`.
4. **The first I/O error ends the handle** (`dead`). Retrying a failed fsync is unsound on Linux.
5. **SQL is a client of a transaction**, never of pages: its theorem is about `KvTxn::view()`, so it inherits
   atomicity, isolation and durability without mentioning them.

## The end-to-end theorem

For every `D: Disk`, `kvdb::Db<D>` has a view `(kv: KvMap, open: Map<TxId, Seq<TxEv>>)`, and:

- **T1 Durability and atomicity.** Between calls a crash recovers exactly `kv` (`durable`). During a call that commits, it
  recovers `kv` before or after that transaction (`atomic`); no other call changes what a crash recovers.
- **T2 Strict serializability.** When `commit(t)` returns `Ok`, the transaction's calls with their results `evs` satisfy
  `legal(old.kv, evs)` and `new.kv == after(old.kv, evs)`: every result any client saw in a committed transaction is
  what it would have got running alone, in commit order. When it returns `Conflict`, `kv` is unchanged and something was
  committed since `begin(t)`.
- **T3 Recovery.** `open` on any disk whose crash images all recover returns, if `Ok`, the database `rec(blocks)`,
  durable; a crash during `open` recovers to a state a crash before it could have.
- **T4 SQL.** Each statement's result and effect are `sem(stmt)` on the relational reading of the transaction's view.
- **T5 Termination.** Every call returns (Verus' `decreases`), so T1 covers a crash inside a call.

T1 to T3 chain over a whole life, crashes included: the states after any history of calls, crashes and reopens are
`serial` runs of the committed transactions, and an acknowledged commit is in every later state.

Not claimed: a bound on running time or space, progress under contention (a transaction may conflict for ever), or that a
healthy disk never returns `Err` (`DbError` other than `Conflict` is always allowed, and says what did not happen).

## Premises

`TRUSTED.md`: P-DISK (the `Disk` contract), P-ADAPTER (`dbos` forwards), P-OS (memory, loading, allocator), P-SPEC (the
specifications themselves).
