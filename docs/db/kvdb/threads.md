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

## Reads side by side

`read`, `read_scan` and `read_seek` of a `Txn` give the answers of `get`, `scan` and `seek`, but take the lock only for reading, so any number run at once. What they asked stays in the handle
(`db_txn::heard::Heard`, a read set and the ghost calls). The next call that is no read tells the database (`TxnDb::tell`), so a commit answers for them as for any other.

- *Proved:* the answer is that of `view()`, and `calls()` has it (`read_on`). When the handle writes, commits or aborts, the common history has all its calls, so `ended`, `failed` and `Past::theorem`
  are as they were.
- `past()` does not have such a read before that (`told()`); `tell` asks for it, and `get`, `scan` and `seek` still give it with each answer.
- `abort` on a database whose device failed answers `Closed` if there are reads that were not told: there is no evidence of them.
- `read_chunk` is `read_scan` in pieces. A backup is made with it (`backup.md`).
- `db-guard` uses them for all its reads. Its gate is a `std::sync::RwLock`.

## A flush beside everything else

`Shared::depart` takes the device out of the database, `Flight::flush` writes and flushes without any lock, `Flight::land` gives it back. `sync` is the three in one.

- *What goes on meanwhile:* `begin`, `put`, `delete`, `abort`, and every read whose pages are in memory. A read that needs the device, a commit and `sync` answer `Error::Busy`. After a read that is all:
  the transaction goes on and may ask again. (`get`, `scan` and `seek`, which write to the common history, answer it always; `read` and its like only when they must.) **A commit that answers `Busy` has ended its transaction**, nothing of it is kept, and `failed` has the evidence (`Abort`). `close` answers `None`.
- *Proved:* `land` that returns `Ok` gives the evidence that `sync` gives (`live()`, the history ends with `Sync`). So each layer's `land` has the `ensures` of its `sync`, from the state `lend` left; the
  trait says so in `Kv::flushed` and `VersionedStore`. While it is out, the database's specification speaks of the device as it was when it left (`Vol::left`), and `Vol::land` replaces that by what came back.
  `Busy` itself comes without evidence: no contract says that a flight was out, only the code does.
  There is at most one flight: a ghost token under the lock names it, so `land` cannot be given another one's device.
- *Not proved, since no contract can:* that a flight lands. A `Flight` dropped takes the device with it, and the database then answers `Busy` for ever. What was durable stays so.
- *A `Past` taken while the device is out* speaks of the device as it was when it left. What a crash in the middle of the flush leaves is said by the `Past` that `land` gives: its `moments` have
  every state the device went through (`TRUSTED.md`, "The argument about time").

`db-guard` uses it for every `commit` and `sync`, and nobody sees `Busy`. One thread flushes for all commits that wait, so commits of many threads share flushes; it lets those that already wait to append go first.
Commits wait while the device is out, and so do reads of pages that are not in memory; the next flush starts after them, so each waits for one flush, not for many.

**A commit is seen by others before it is on the drive**, as in PostgreSQL and every database with group commit. A transaction that read it is itself told `Ok` only when what it read is durable: `commit` waits also if
the transaction wrote nothing. Who reads and then drops or aborts the transaction, or acts on what it
read before `commit` returned, may have seen a commit that a crash then takes back.

**The log is emptied there too.** When less than a quarter of the log would be free after the flush, the device leaves with the log's pages (`Vol::lend`; the pages are shared, not copied), and after the flush it writes them where
they belong. Reads of what is in memory go on; the database still answers from its own table of the log's pages, which `land` empties into the cache, so what was changed lately stays in memory. A commit finds the log full, and empties it under the lock, only if the commits since the last
flush left need more than that quarter. The commits that wait for such a flush wait for the checkpoint too. What a checkpoint must read is read before it writes; if that fails the log stays as it is, the commits are durable, and the commit that needs the room says what is wrong. `reads_beside_a_checkpoint`
stops the device in the middle of a checkpoint until others have read.

**A scrub beside others** (`Db::check`) lets go of the database after every 64 pages, so a commit waits for that many reads at most; while a flush is out it waits, as other reads of the device do.

Tested (`db/guard/tests/flights.rs`): after each `Ok`, the image of what was flushed, alone or with any part of what was not, is opened and searched; errors and panics at any read, write and flush.

The cache holds 2048 pages (8 MiB) if `set_cache` does not say more; what is not in it waits for a flush. It is in 16 parts with a lock each, held while a page is looked up; who asked shares the page, it is not copied.

**Measured** (`db/guard/examples/readers.rs`, 20000 rows, all in the cache, 4 virtual CPUs that other work used too; two runs each, so read it as proportions). "Before": one lock for every call, a commit's
flush included. Each flush was made 1 ms longer than this machine's 40 us, as on a consumer SSD; a commit has two.

| | before | now |
|---|---|---|
| reads/s, 1 thread, beside a writer that commits without a pause | 131000 to 157000 | 479000 to 490000 |
| the same, 2 threads | 165000 to 270000 | 488000 to 501000 |
| the same, 4 threads | 280000 to 336000 | 436000 to 460000 |
| commits/s, 1 writer | 384 to 389 | 389 to 397 |
| commits/s, 2 writers | 358 to 376 | 424 to 434 |
| commits/s, 4 writers | 353 to 360 | 880 to 967 |
| commits/s, 16 writers | 369 to 375 | 2757 to 2794 |

- Two writers gain little: each commits while the other's flush is out, so they take turns.
- With the drive's own 40 us a flush is no longer than the work around it: reads beside a writer are as fast as before (250000 to 550000, from run to run), commits of 16 writers twice as many.
- Without a writer, reads were 540000 to 640000 a second with any number of threads: on this busy machine they do not grow with them. An earlier run on it, with less beside, gave 627000 for one thread and 980000 for four, and
  357000 for four before.


## SQL

`dbkv::session::many`: a `Sql` behind the same lock, and handles.

- **`Session`** is a connection. `run` takes the lock alone and is `Sql::run`. Its contract, `Session::ran`, names the database before and after the call and says what `Sql::answered` says of them; before it was
  everything this client knew of, and its transaction is as it left it.
- **`Reader`** is a connection in a transaction that only reads. `query` runs a statement on it and takes the lock for reading for each access to the store, not for the statement: so a SELECT of a minute stops no
  writer, and its own waits are short. An `Ok` is what the statement means on the tables of the snapshot; those are what all commits up to some place in the log lead to, and with `reader_after` that place is not
  before what the caller knew. A statement that tries to write is refused (`ReadOnly`), and nothing was written.
- **An answer in an open transaction** rests on what had committed when that began (`Session::grounded`). If the BEGIN was lazy and saw a commit that is not on the drive, each answer says so until it is.
- **A copy belongs to its reader.** `Reader::copier` gives a `Copying`, which reads that snapshot and no other; a type invariant has what `SqlSnap::finish` demands of its caller. `fetch` reads the source and `store` writes the copy, so
  a device of the copy that panics leaves the source alone.
- **"All that had committed"** is what the client can name: `depart_after(p)`, `sync_after(p)` and `close_after(p)` give evidence that has all of `p`.
- **How often a commit is alone.** Twice, if nobody else is about to commit: `run_off` runs the statement and lets the device depart in one step, and `land_with` brings it back, takes the snapshot for new readers and ends those that were
  given back meanwhile (`Reader::shed` puts them in a bin and waits for nobody). If others wait to commit, the flight waits for them, so that they share it.
- **Opened again.** `db_guard::sql::Sql::reopen` is plain Rust around `Many::close`, `Sql::sync` and `Many::new`, so nothing of this is proved. What `run` or `sync` said is on the drive before the device is dropped, or who waits for it gets
  `Io`. A session whose `run_lazy` is not known to be on the drive gets one `Io` if the flush in `reopen` failed (`Session::owes`); `Sql::sync` knows nothing of the time before. A statement that was refused as `Closed` because of it is run on the
  new database, since nothing of it was done. `Told` does not go on from one `Many` to the next: `theorem_sql_lives` joins them. Tested in `tests/{storm,reopen,memory}.rs`.
- **In a file.** `db_guard::file::SqlFile` is `Sql` with a path: `Full` leads to a `reopen_since` that makes the file longer by a quarter, at least `Growth::step`, zeros written and flushed (`TRUSTED.md`: fully allocated). The database
  is open meanwhile, on the blocks it had, and is closed only once the file is longer. So if it is at `Growth::most`, or the drive has no room (the file is cut to its old length), `Full` is the answer and nobody's transaction ends;
  after a drive without room the next try is a second later. The file stays open and locked throughout (`db_disk_file::Held`): no other process comes in between, and it is the same file even if it was renamed or deleted. If the flush before a
  growth failed, `SqlFile::sync` says `Io` once to each clone. A statement that needs more pages than there are and more log than there is grows the file first and is `TooBig` then.
- **A crash during a shared flush**: `sqllives::lemma_sql_in_flight` makes it a life of `theorem_sql_lives`.
- **`Told`** is the evidence, as `Past` is for keys and values: the log of transactions so far, which explains all answers and leads to the committed tables. Of two one begins the other.
- **`close`** gives the `Sql` back with that log, so `Sql::theorem`, `Sql::lemma_space` and `sqllives` go on from there. That is also how a crash enters: no second theorem about it.

Why it was cheap: `Sql::run` always said that it leaves other connections alone (`rest_kept`), and a snapshot is a connection. What the reader needs is not the same tables but the same entries, and equal
tables are equal entries (`rel::lemma_same_map`), as in `session::copy`. Nothing in the proof of `Sql` changed but one clause, that a device which cannot fail stays one.

**Commits share flushes.** `Sql::run_lazy` commits without a flush. `Sql::late` is how many of the last transactions a crash may take back; what is left is always a beginning of the log (`Sql::left`,
`sqllives::kept_more`). `depart` takes the device out, `Flight::flush` runs without the lock, `Flight::land` gives it back, as with `Shared`. Meanwhile `Sql` is `sound`, which is `inv` but for the device: snapshots begin and
end, readers read what is in memory, and `Session::run` is refused as `Busy`. All statements wait, not only commits: a statement may need any page, and one that waits is better than one that
fails in the middle.

**What a client knows to be safe** is `Told::safe`: so many transactions, from the first on, no crash takes back. It is a count that only grows, held by the lock like the log. `sqllives::theorem_safe`: at any later time, also while a flush is out, whatever
other threads did since, the tables found after a power failure are those of a beginning of the log that has these transactions. `Session::run` gives it for its own commit, `land` for all that had committed.

**In `db-guard`** `run` is `run_lazy`, and then a wait for a flight that left after it. The door serves those who need the device in the order they came, so a leader takes everybody with it who waited for the last
flight. One that was just told comes too late for the next, so of n busy sessions half go together: 8 sessions, 96 commits, 42 to 52 flushes, two a flight, where one session would need 192. Who only begins or ends a
snapshot takes turns with them: without that three busy readers let 7 transactions through in two seconds, with it 426 and more. An answer that saw what another session has just committed waits too;
a statement in an open transaction does not, since it sees what its BEGIN saw.
A reader need not wait: with each landing, in the same step, the leader takes a snapshot (`land_with`), if somebody asked for one since the last. All that has committed is then on the drive, and nobody was told of
anything later until the next landing, so whoever asks for a reader until then gets this one, and no lock is taken.
That the wrapper waits long enough is argued in `Inner::settle` and tested, not proved: the proof says what a landing means, plain Rust which landing is waited for.

## Decisions

- **`vstd::rwlock::RwLock`**, taken for reading by `read` and its like, for writing by all other calls. It is verified; what it trusts, `std`'s atomics and
  `vstd`'s cell and ghost resources, is trusted code of `vstd`, so part of "Verus" in `TRUSTED.md`. A `std::sync::Mutex` would need a
  specification of our own, an added premise. The price is that it spins; hence the gate in `db-guard`. For the same reason it asks for a `Sync` device.
- **One log of events and device states**, ghost, in the order they happened (`past::Step`). Two logs would not say which commit came before
  which write, and `lemma_power` needs that.
- **A log step holds what a device state recovers to, not the state**: a call's contract (`TxnDb`, `Kv`) keeps `hist()`, not `past()`.
  A `Past` ties the two again for its own moment (`moments()`). For the lead: no contract says that `db::past` after a call begins with
  `db::past` before it, only that what those states recover to is kept. Nothing proved is wrong, but a reader may expect the stronger.
- **`db-guard`, plain Rust, for what Verus cannot write.** Its `Drop` may take no lock (`no_unwind`, `opens_invariants none`). Nothing proved rests on it. The functions it calls
  have no preconditions, but for those of who hands over a database (`Many::new`: one that `Sql` made) or a device for a copy (`Disk::ready`, true of every device nobody has lent out): a mistake there leaves a transaction open or a thread waiting. It aborts
  a dropped transaction, closes the database with its last clone (`vstd`'s lock leaks what it holds, open files and their locks included; the test
  on files found this), lets waiters sleep in a `std::sync::RwLock` in front of the lock, and turns a panic into `Closed` for everyone, or `Io` for whoever waits for a commit or `sync`: it may be on the drive.
- **One call at a time but for reads and flushes.** A lock for each part of the database would let writers run side by side too, but `put` and `delete` take microseconds, and the order of the commits, which the
  theorem is about, would no longer be the order of the lock.
- **The device is moved out, not shared.** Two owners of one device would each have to say what the other did to it. Moved, its contract is what it was, and no premise is added.
- **`Busy` ends a refused commit** instead of giving the handle back, as every failed commit does. `db-guard` waits before it commits, so it never happens there.

`db/guard/tests/threads.rs`: writers and readers on threads (no increment lost, a sum never torn, abort on drop), a panic, and real files.
