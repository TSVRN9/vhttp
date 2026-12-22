# Transactions (db/txn): interface

Signatures and contracts: `db/txn/src/{history,store,db,mvcc}.rs`; they win over this file.

## The claim: `history`

A history is the list of what clients asked and were answered: `Begin`, `Call` (a `dbspec::serial::TxEv`, with its answer),
`Commit`, `Abort`, `InDoubt` (a commit the store failed), `Sync`.

- `strictly_serializable(h, s0, s1)`: some order of exactly the committed transactions, run one by one from `s0`, gives every
  answer in `h` and ends in `s1`; a transaction that had committed before another began comes first; and every other
  transaction, open or aborted, also saw one state of that order (opacity).
- `crash_consistent(h, s0, now, s1)`: a crash may leave `s1`. The serial order that explains every answer and ends in the
  committed state `now` has a prefix, holding every synced transaction, that leads to `s1`; or `s1` is `now` with a commit in
  doubt on top. `lemma_crash_exact`: all commits synced and none in doubt, then `s1 == now`. `lemma_crash_serial`: what is
  left is a serial run of whole transactions, closed under "had committed when it began".

## Below: `store::VersionedStore`, and `mvcc::Mvcc<K: dbspec::seams::Kv>` which implements it

`Mvcc::open(kv)` needs nothing but the lead's `Kv` seam: `kv` holds the newest version and commits batches atomically, and
`Mvcc` keeps in memory what open snapshots need of older versions: one undo record between two neighbours that somebody reads
(`vers()`, `merge(ver)`), so at most as many as there are open transactions, and two (`TxnDb::lemma_layers`). So the composition is
`TxnDb::start(Mvcc::open(btree_kv))`. The trait keeps `append` and `sync` apart, as `Kv` does.

## Above: `db::TxnDb<S: VersionedStore>`

All calls need `inv()`, all but `abort` need `!dead()`, and those on `t` need `active(t)` (check with `is_active`).

| call | answer | history |
|---|---|---|
| `open(store)` | a database whose `init()` is what the store holds | empty |
| `begin()` | a new id; `snapshot(t)` is the committed state | `Begin` |
| `get(t, k)` | `lookup(seen(t), k)` | `Call Get` |
| `scan(t, lo, hi)` | `is_scan(.., seen(t), lo, hi)` | `Call Scan` |
| `chunk(t, from, to, most)` | the next entries of `[from, to)` in `seen(t)`, at most `most`, and where to go on. It reads at most `deep()` pages for one search, and one search more for each entry that is hidden; none is hidden from a transaction that wrote nothing and has the newest snapshot | `Call Scan`, up to there |
| `seek(t, from)` | `is_seek(.., seen(t), from)`: the first entry at or after `from` | `Call Scan`, up to that entry |
| `write(t, k, v)` | nothing; `seen(t)` changes | `Call Write` |
| `commit(t)` | `Ok`: committed and durable. `Conflict`: only if a transaction that committed since `t` began wrote a key `t` observed (`history::overtaken`) | `Commit, Sync` or `Abort` |
| `commit_lazy(t)`, `sync()` | the two halves: many commits, one flush. Until the `sync` a crash takes back the `waiting()` newest commits, or some of them if the log filled up | `Commit`; `Sync` |
| `savepoint(t)` | nothing; `saved(t)` is what `t` sees now, in place of the savepoint before | none |
| `undo(t)` | nothing; `seen(t)` is `saved(t)` again. What was read since stays read, as an answer was given | `Call Undo` |
| `abort(t)` | nothing; also after a failure | `Abort` |

`Err(Io)` from `commit`, `commit_lazy` or `sync` leaves the database `dead()`: abort what is open, drop it, open again.
Any other error from a commit left no trace of `t`, which has ended. A failed read ends nothing.

Every error has a cause. A read fails only if the store may (`faulty()`); `begin` only when all ids are used (`Full`); a commit only for `Conflict`, or if the
store may fail, or if the writes do not fit it (`Full` or `TooBig`: `!has_room(t)`, by `VersionedStore::fits` of `buffer(t)`, and `Full` only if `crowded(t)`: the pages
left are no more than those writes can change, or no number is left). Every other error only if it may fail.

`seek` makes one descent, and past what `t` itself deleted one for each leaf (`VersionedStore::chunk`). The write set and the read set are lists in
runs (`runs`): a key goes in at any place in O(log n) comparisons and at most 512 moves. `TxnDb` does not know the limits of an entry; `api` and SQL's map
check them before they write.

`TxnDb::theorem(&self)`: `strictly_serializable(history(), init(), state())`, and every state a crash now recovers is
`crash_consistent` with the history. `hist()` is by definition `store().hist()`, and `Mvcc`'s is `kv().hist()`; `store()`, `kv()`
and `Mvcc::lemma_kv` let the layer above carry the claim down to the devices. `crash_safe` in the ensures of a mutating call covers a crash inside it.

## Notes for the other layers

- Lead, T2: a transaction that wrote nothing never conflicts. It is serial at its snapshot, not at its commit, so T2's
  "`legal(old.kv, evs)` at commit" holds for transactions that wrote; for the others it is `legal(snapshot(t), evs)`.
  `history::strictly_serializable` is the statement that covers both.
- The crate was moved from `crates/db-txn` to `db/txn` by the lead (the server's gate fails on an unlisted directory in `crates/`).
- Why it is built this way, what is proved and what is not: `design.md`.
