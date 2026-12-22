# Review of SQL from many threads

Of `0ff33b8a`: `dbkv::session::{many, told, adopt}`, `db_guard::sql`, `db_cli::adopt`, by a reader who had no part in them. Bugs were shown by tests, now in `db/guard/tests/storm.rs` and `db/cli/tests/adopt_more.rs`; gaps
in contracts by an implementation that would satisfy them and be wrong.

- **M1.** `run_lazy(BEGIN)` after a commit of another session that is not on the drive, then `run(SELECT)`: it answers at once what a crash takes back.
- **M2.** `many::Reader::finish` requires that the copier is this reader's. Plain Rust can fill one copier from two readers and gets a `Sql` whose index and rows disagree.
- **M3.** `adopt` refuses a good file: a long text and the index on it, made by two transactions, do not fit the log of the model in one.
- **M4.** A panic of the device that a backup writes closes the source for all threads.
- **M5.** `sync` and `depart` promise that all of the log they return is safe, not that this log has what had committed. **M6.** `close` the same.
- **M7.** No theorem speaks of a crash while a shared flush is out.
- **M8.** `Many::check` may always say "no damage"; `Reader::query` may refuse every SELECT as `ReadOnly` or `Closed`; `end` may do nothing.
- **M9.** `adopt` writes a model as long as the file, also if that is mostly a hole.
- **M10.** Who lands a flight waits in a crowd with those who begin and end sessions.

Looked for and not found: a hang or a lost wakeup (also with a model of the door that tries all orders of 2 to 4 threads), an `Ok` after a failed flush, a connection or a device that is never given back, a file that `Sql::adopt` takes wrongly.

## `reopen`, a second look

Of `72a74c57`, only `db_guard::sql` (plain Rust), by another reader. All shown by tests that failed; now in `db/guard/tests/{reopen,memory}.rs`.

- **M11.** A `reopen` whose last flush failed answered `Ok`, and so did every later `sync`, though lazy commits were gone.
- **M12.** A panic of the device during that flush made every later call wait for ever, dropping the database too.
- **M13.** A commit whose own flush of a full log failed was answered `Closed` (nothing was done) and not `Io` (nobody knows).
- **M14.** A session that moved to the new database while the next `reopen` was under way was told that its new transaction was gone. No data was wrong.
- **M15.** `check` took a `reopen` for a device that had failed. **M16.** `backup` told a failed flush as `Full`.
- **M17.** In a transaction that began while something was late, each statement flushed for other sessions' commits.
- **M18.** Snapshots piled up while a session did nothing but wait for its ROLLBACK.

Looked for and not found: a statement done twice, two threads that flush, a device open twice, a missed commit within one opening. Not looked at: a device that panics in its own `drop`; `open` that uses the same `Sql`, which waits for itself for ever (the
doc comment forbids it).
