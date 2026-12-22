# The database for threads (`dbkv::shared`, `dbkv::past`, crate `db-guard`)

`Shared<D>` is a `Database` behind a lock, `Clone`, and `Send + Sync` when the device is both. `begin` gives a `Txn`, a handle that is the
only way to its transaction. No method has a precondition. A plain Rust program uses `db_guard::{Db, Txn}`, the same calls in a thin
wrapper (below).

## What is proved

**One handle, alone.** A `Txn`'s contract speaks of nothing but the handle: `get`, `scan` and `seek` answer from `view()`, the committed state when
it began (`snap()`) under its own calls (`calls()`), and `put` and `delete` change it. No other thread can end or change the transaction:
the handle owns a ghost token for it (`GhostPointsTo` of `vstd::resource`), and the lock's invariant says that every token out there is right.

**All threads together.** `past::Past` is ghost evidence that part of the database's history has happened. Every handle carries one, commits
and `sync` return one, and it can be copied and compared.

- `Past::theorem`: its history is well formed and strictly serializable, and the device then recovers to a state `crash_consistent` with it,
  exactly the committed one if no call had failed with `Io` (`live()`).
- `Past::lemma_one`: of two of one database, one is the beginning of the other. So whatever any set of threads was told stands in
  one history, and `theorem` of the longest covers them all. This is what "the history is in the order the calls took the lock" means as a theorem.
- Real time: a call's `Past` follows the handle's earlier ones; `begin_after(p)` begins after all in `p`, so `lemma_begun_after` puts it after
  every commit there.
- `Past::lemma_power`: if the machine stops inside a call of any thread, the device recovers to what a history between the two `Past`s around that
  call allows, with that call done, half done (committed, not synced) or not done. `lemma_kept`: every transaction synced in the earlier is in it.
- `Txn::commit`: `Ok(p)`: `synced(p.history(), id())`, with exactly the calls of the handle. `Err`: `failed` says what the history's last event is;
  `Conflict` only if `overtaken`, `Io` only if the device may fail (`names().faulty`), and so for a read that fails. `begin` fails with evidence that all
  numbers are used.
- A commit refused as `Full` had no room (`past::short`): in the committed state of that moment, `Past::now()`, the pages nothing uses were no more
  than the writes of the transaction can change (`dbpager::kv::work`), or all version numbers were used. That holds on a device that may fail too:
  its failures are never called `Full`. `TooBig`: the writes do not fit the log. `Now` is in the log of the `Past`s, so all of them agree on it.
- `close` returns the `Database` and a `Past` that agrees with it, down to the device.

**Not proved:** that a waiting thread gets the lock (`vstd` says so of its lock), so termination (T5) is for a call that has it; anything
after a panic of a device under the lock (never released, so all others wait for ever; `db-guard` avoids that).

## Decisions

- **`vstd::rwlock::RwLock`**, always taken for writing, since reads record what they read. It is verified; what it trusts, `std`'s atomics and
  `vstd`'s cell and ghost resources, is trusted code of `vstd`, so part of "Verus" in `TRUSTED.md`. A `std::sync::Mutex` would need a
  specification of our own, an added premise. The price is that it spins; hence the gate in `db-guard`. For the same reason it asks for a `Sync` device.
- **One log of events and device states**, ghost, in the order they happened (`past::Step`). Two logs would not say which commit came before
  which write, and `lemma_power` needs that.
- **A log step holds what a device state recovers to, not the state**: a call's contract (`TxnDb`, `Kv`) keeps `hist()`, not `past()`.
  A `Past` ties the two again for its own moment (`moments()`). For the lead: no contract says that `db::past` after a call begins with
  `db::past` before it, only that what those states recover to is kept. Nothing proved is wrong, but a reader may expect the stronger.
- **`db-guard`, plain Rust, for what Verus cannot write.** Its `Drop` may take no lock (`no_unwind`, `opens_invariants none`). The crate calls only
  functions without preconditions and nothing proved rests on it: a mistake there leaves a transaction open or a thread waiting. It aborts
  a dropped transaction, closes the database with its last clone (`vstd`'s lock leaks what it holds, open files and their locks included; the test
  on files found this), lets waiters sleep in a `std::sync::Mutex` in front of the lock, and turns a panic into `Closed` for everyone.
- **One call at a time**, a commit's flush included. Group commit is `commit_lazy` by many and one `sync`; only the `sync`
  flushes, but it holds the lock while it does.

`db/guard/tests/threads.rs`: writers and readers on threads (no increment lost, a sum never torn, abort on drop), a panic, and real files.
