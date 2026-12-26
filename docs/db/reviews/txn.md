# Review of db/txn (at fef2aced)

What is judged is the statements: `history.rs`, `store.rs`, the `ensures` in `db.rs`. Worst first. `Status` is as of the end of branch `phase-db-review`; each fix is a commit after this file.

## T1. A crash may reorder acknowledged writes, by the statement

`crash_consistent(h, s0, s1)` asked for *some* serial order of the kept transactions. It need not be the order that explains
the answers and the current state. Run: `t1` and `t2` begin; `t1` writes `x = 1`, `t2` writes `x = 2`; `commit(t1)` and
`commit(t2)` both return `Ok`. `state()` is `{x: 2}` and `t3` may read 2. The order `[t2, t1]` has no duplicate, holds every synced
transaction, breaks no real-time edge (they overlap) and no answer. So `crash_consistent(h, {}, {x: 1})` was true: recovery to
the older value met the theorem, and so did keeping `t2` without `t1` when neither was synced. The prose claims more ("a crash
leaves some version between the last synced and the newest"; T1 of `architecture.md`: "a crash recovers exactly `kv`"), and the
engine does more.

Status: **fixed**. One order now explains every answer, the current state and what a crash leaves, which is a prefix of it that
holds every synced transaction, or all of it and then the one in doubt. `history::lemma_crash_exact`: when every commit was
synced and none is in doubt, the state recovered is the current one. `lemma_crash_serial`: the old statement follows.

## T2. `commit` said nothing about the history when it returned `Err(Io)`

The `ensures` covered `Ok` and `!(e is Io)`. Run: `commit(t)` returns `Err(Io)`. Then `history()` and `state()` were
unconstrained: the theorem still held, but of a history that need not contain what this client was told, or the calls
before. A database that rewrote its history there would have met the contract.

Status: **fixed**. The state and history are either the old ones with `InDoubt { t }`, or those after `Commit { t }` with no `Sync`
(the flush failed): in both a crash keeps `t` whole or loses it.

## T3. The crash record could not be tied to a device from outside

`TxnDb::hist` and `Mvcc::hist` were closed. `open` equates the record with the `Kv`'s, but after the first commit only
"it grew" was known, not that what it grew by is what the `Kv` recorded. Run: `open`, `commit`; `kvdb` must show that a crash of
the *disks* now recovers a state in `db.hist().last()`, and no exported fact says so. The end-to-end theorem was not composable.

Status: **fixed**. `TxnDb::store()` and `Mvcc::kv()` name the layer below, and `hist()` is, openly, `store().hist()` and `kv().hist()`.

## T4. A transaction's read set grows with its calls, not with the keys it read

`ReadSet::add` pushed a span unless it began exactly where the last ended. Run: one transaction calls `get(t, "k")` 10^6 times (an
SQL join probing one row): 10^6 spans, three allocations each, and `commit` tests each one against every commit since. No
document said so.

Status: **fixed** for a span that a span held already covers, wherever it is: `add` drops it. The spans are kept sorted by
their lower ends and disjoint, so both the memory and the commit are bounded by the distinct keys and ranges read.

## T5. Old snapshots make reads slow, unstated

`Mvcc::get` looks in every undo record since the snapshot; `scan` merges each; `seek` asks each at every step. Run: a
report holds a transaction open while others commit 10^6 times: each of its `get`s is 10^6 binary searches and each `scan`
10^6 merges of the whole range. Also `append` reads the old value of every key written, open snapshots or not. `design.md`
gave only the memory and the cost of commit.

Status: **documented** in `design.md`. The remedy is one index from key to versions in place of a list per commit; no statement
changes.

## T6. A read error during a commit ends the database

`Mvcc::append` reads the old values first. If that read returns `Io`, nothing was written, yet the store goes dead and the history
says `InDoubt`. True (in doubt allows "not there") but weaker than what is known, and every other open transaction is lost for
one bad page; a `get` with the same error costs nothing. `Err` that is not `Io` is allowed to mean "nothing changed", but there is
no error that says "read failed".

Status: open, by design (architecture decision 6). Would need a `DbError` in `db/spec`.

## T7. Smaller

- `begin`'s `Err` was not said to be `Full` in the `ensures`, only in prose. **Fixed.**
- `KvTxn` has no `seek`, so SQL through `Handle` must scan. In `db/spec`: see `spec.md`.
- `TxnDb` has no way to give the store back. A caller in one process that must reopen after `Io` drops it, and the proof of
  the next life starts from the crash premise. Harmless.

## Checked and found right

- Phantoms: `Scan` is legal only if it lists exactly the range at the transaction's place in the order, absent keys included.
  A seek is recorded as the scan up to the entry found, so an insert before that entry conflicts and one after it does not.
- Aborted and open transactions: `saw_first` puts each at one state of the *same* order, after all that had committed when it began.
- A crash inside a call: `crash_safe` speaks of every moment the call added; `begin`, reads, writes and `abort` add none.
- A commit acknowledged by `commit_lazy` alone may be lost, and with it all that read from it, since those began later or conflict.
- The preconditions can be met: `is_dead` and `is_active` decide them.
- What the engine asks of `Kv` (`atomic`, `durable`, `Err` that is not `Io` changes nothing) is what `dbspec` states, and `MemKv` meets it.
