# Transactions: design

## Choice: multi-version, optimistic, validated at commit

A transaction reads the version that was newest when it began, buffers its writes, and remembers the key ranges it read.
At commit it conflicts if any key in those ranges was written since; else its writes become the next version. This is
FoundationDB's scheme (and Hekaton's optimistic mode). A transaction that wrote nothing commits at its snapshot, always.

Why not strict two-phase locking: it needs a lock table with ranges (phantoms), a deadlock argument, and blocking, which an
embedded library with one caller at a time cannot do; readers would stop writers. Why not snapshot isolation with SSI
(PostgreSQL): it aborts on dangerous patterns in a dependency graph, more code and a harder proof, to allow some commits
that validation refuses. SSI could replace `stale` later without changing the claim.

Consequences:

- Serial order = commit order for writers, which is strict serializability; readers sit at their snapshot. No lost real time:
  a transaction that begins after a commit sees it.
- Phantoms: a scan observes its whole range, present keys or not; a seek observes up to the entry it found. So SQL
  predicates over ranges are safe with no next-key locks.
- Blind writes never conflict with each other.
- A transaction that will abort still saw one committed state (opacity), so SQL need not defend against torn reads.

## Layers inside the crate

| module | what |
|---|---|
| `history` | the claim; read this one to know what is proved |
| `serial` | the proof with no code: a ghost model, one lemma per step, `lemma_serializable`, `lemma_crash` |
| `why` | that a `Conflict` is a real one |
| `store` | the trait below: versioned map + commit log (`append`, `sync`, `forget`), and its crash contract |
| `mvcc` | that trait on `dbspec::seams::Kv` |
| `db` | the engine; every call's `ensures` ties its answer to the event it records |
| `batch`, `range`, `merge`, `seek`, `key`, `model` | sorted write sets, read sets, scans and seeks through them, the algebra |
| `handle`, `mem` | `KvTxn` on one open transaction; an in-memory `Kv` for tests |

Decisions:

1. **One trait for map and log.** A crash leaves some version between the last synced and the newest, whole. How log records
   and tree pages get there is the store's business, so a journaled B-tree (`Kv`, today), a logical redo log or group commit
   all fit without touching the engine. `append` and `sync` are apart for the last of these; `commit` is both.
2. **Crash contract as a record that only grows** (`hist`, as in `dbspec`). A call cannot leave a moment out, so nothing about
   crashes is taken on trust here; the premise about disks is `docs/db/TRUSTED.md`'s, and this crate adds none.
3. **Undo in memory** (InnoDB's scheme, without its undo log). The `Kv` holds only the newest version, so old versions cost
   nothing on disk and nothing at recovery. They are dropped as soon as no open transaction reads them
   and a `sync` (or a full log) has made a later version durable. The records of two neighbouring versions become one when nobody reads
   the version between them, the smaller put into the larger (`batch::fold`), so a snapshot that stays open for long costs a read one record and not one for each commit since.
4. **In doubt.** When the store dies in a commit, the client is told `Io` and the history says `InDoubt`: after a reopen the
   transaction is there whole or not at all. Claiming either would be false.
5. **One caller at a time** (`&mut self`). Transactions interleave call by call. A program with threads puts the database
   behind a mutex; the proof then covers the order in which the calls got it.

## What is proved

- `TxnDb::theorem`: after any sequence of calls the history is strictly serializable from `init()` to `state()`, and whatever
  a crash now recovers is `crash_consistent` with it. `crash_safe`, `crash_safe_commit`: the same for a crash inside a call.
- Each answer is right for the transaction's own view; `abort`, `Conflict` and every error but `Io` leave the state as it was.
- `Conflict` only when a transaction that committed after `t` began wrote a key `t` observed (`history::overtaken`).

Checked by hand that the proofs depend on what they should: they fail when validation is skipped, when `get` does not record
its key, when versions are dropped too early, and when a read uses the wrong undo record.

## What is not

- Several lives: `init()` of a database is what recovery returned, and `crash_consistent` says how that relates to the life
  before; the chain over many crashes is `kvdb`'s theorem to state.
- Progress: a writer can conflict for ever. Time has no proved bound. A long-open transaction keeps in memory what was changed since its snapshot, each
  key once, and its commit costs (disjoint ranges read) x (commits since) x log(writes).
- Reads at an old snapshot look in at most (open transactions + 2) undo records (`lemma_layers`). An index from key to versions would replace the list without changing a statement.
- The pages a `chunk` reads are a ghost number that the store fills in from its `Reader`. That nothing else was read is seen by reading `TreeKv::chunk`, not proved: `&self` has no
  counter that a caller could compare.
- `append` makes no lookup of its own: the undo record is made of what `Kv::append` gives back. A long value that is replaced is therefore read, though
  its pages have to be read to be freed anyway.
- The read set keeps disjoint ranges in key order (`range::spread`), so it is as large as what was read, not as the number of
  calls; a read that adds a range in the middle moves the ranges after it.
- `put` into a write set is a sorted-vector insert: linear in the transaction's size unless keys arrive in order.
- `scan` returns the whole range at once; `chunk` returns the next entries, at most so many, and where to go on.
- The pages read are bounded for a call of `Kv::chunk` (`deep`), for a walk of them (`dbspec::walk::lemma_walk`) and for `seek::read_over`. The
  contracts of `TxnDb` and `OrderedMap` do not carry pages, only calls.
