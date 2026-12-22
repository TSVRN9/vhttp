# The database (db/kvdb, crate dbkv): interface

`db::Db<L, P>` is `TxnDb<Mvcc<TreeKv<L, P>>>`: the calls are those of `docs/db/txn/interface.md`. `L` is the log's device, `P` the pages'.

- `db::create(log, file)`: an empty database on two fresh devices. The page device needs at least a few blocks; the log's size
  bounds a commit (one 4100-byte entry a page). A crash before it returns can leave anything, and `open` may not be called on that: create
  under temporary names, then `FileDisk::publish` the page file and, last, the log. Where the log has its name, there is a database.
- `db::open(log, file)`: the database a crash or an orderly end left.
- On `Err`, `open` gives the devices back (`NotOpened`): close them and open afresh. A crash after it is no worse than the one before.
- `lives::theorem_lives`: the claim over any number of lives; `example.rs` is a program over three.
- `db::theorem(&db)`: the claim, between calls. `lemma_power_in_call`, `lemma_power_in_commit`: inside one. `lemma_reopened`: from any of them to
  `open`'s precondition, and what `open` returns.
- `sql::SqlMap::new(&mut db, t)`: transaction `t` as `db_query::map::OrderedMap`.

After `Err(Io)` the database is dead: drop it and `open` again, on a file handle that reads the drive (`docs/db/TRUSTED.md`, the adapter).

`tests/crash.rs` runs the compiled code: power cuts at random device operations, during recovery too, with torn and reordered writes;
conflicts; and real files through `db-disk-file`.
