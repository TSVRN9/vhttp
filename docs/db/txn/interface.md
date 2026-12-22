# Transactions (crates/db-txn): interface

Signatures and contracts: `crates/db-txn/src/{history,store,db,mvcc}.rs`; they win over this file.

## The claim: `history`

A history is the list of what clients asked and were answered: `Begin`, `Call` (a `dbspec::serial::TxEv`, with its answer),
`Commit`, `Abort`, `InDoubt` (a commit the store failed), `Sync`.

- `strictly_serializable(h, s0, s1)`: some order of exactly the committed transactions, run one by one from `s0`, gives every
  answer in `h` and ends in `s1`; a transaction that had committed before another began comes first; and every other
  transaction, open or aborted, also saw one state of that order (opacity).
- `crash_consistent(h, s0, s1)`: `s1` is what some of the transactions, whole, in such an order, lead to; every synced one is
  among them, and with each one all that had committed before it began; an uncommitted one only if in doubt.

## Below: `store::VersionedStore`, and `mvcc::Mvcc<K: dbspec::seams::Kv>` which implements it

`Mvcc::open(kv)` needs nothing but the lead's `Kv` seam: `kv` holds the newest version and commits batches atomically, and
`Mvcc` keeps in memory what open snapshots need of older versions. So the composition is
`TxnDb::open(Mvcc::open(btree_kv))`. The trait keeps `append` and `sync` apart, so a store with group commit fits.

## Above: `db::TxnDb<S: VersionedStore>`

All calls need `inv()`, all but `abort` need `!dead()`, and those on `t` need `active(t)` (check with `is_active`).

| call | answer | history |
|---|---|---|
| `open(store)` | a database whose `init()` is what the store holds | empty |
| `begin()` | a new id; `snapshot(t)` is the committed state | `Begin` |
| `get(t, k)` | `lookup(seen(t), k)` | `Call Get` |
| `scan(t, lo, hi)` | `is_scan(.., seen(t), lo, hi)` | `Call Scan` |
| `write(t, k, v)` | nothing; `seen(t)` changes | `Call Write` |
| `commit(t)` | `Ok`: committed and durable. `Conflict`: only if something in a range `t` read was written since it began | `Commit, Sync` or `Abort` |
| `commit_lazy(t)`, `sync()` | the two halves: many commits, one flush | |
| `abort(t)` | nothing; also after a failure | `Abort` |

`Err(Io)` from `commit`, `commit_lazy` or `sync` leaves the database `dead()`: abort what is open, drop it, open again.
Any other error from a commit left no trace of `t`, which has ended. A failed read ends nothing.

`TxnDb::theorem(&self)`: `strictly_serializable(history(), init(), state())`, and every state a crash now recovers is
`crash_consistent` with the history. `crash_safe` in the ensures of a mutating call covers a crash inside it.

## Notes for the other layers

- Lead, T2: a transaction that wrote nothing never conflicts. It is serial at its snapshot, not at its commit, so T2's
  "`legal(old.kv, evs)` at commit" holds for transactions that wrote; for the others it is `legal(snapshot(t), evs)`.
  `history::strictly_serializable` is the statement that covers both.
- Lead: `Kv` in `dbspec::seams` is all this crate needs. The crate is where the owner's task put it, `crates/db-txn`; the
  server's `scripts/rlimit-gate.sh` lists `crates/` exactly, so moving it to `db/txn` is a `git mv` and one path in `Cargo.toml`.
