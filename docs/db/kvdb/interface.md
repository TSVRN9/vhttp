# The database (db/kvdb, crate dbkv): interface

`db::Db<D>` is `TxnDb<Mvcc<TreeKv<D>>>`: the calls are those of `docs/db/txn/interface.md`. `D` is the device, one file.

- `db::create(dev, log)`: an empty database on a fresh device, with a log of `log` blocks. A few blocks must be left for pages; the log's size
  bounds a commit (one 4100-byte entry a page). A crash before it returns can leave anything, and `open` may not be called on that: create
  under a temporary name, then `FileDisk::publish` the file. Where the file has its name, there is a database.
- `db::open(dev)`: the database a crash or an orderly end left.
- On `Err`, `open` gives the device back (`NotOpened`): close it and open afresh. A crash after it is no worse than the one before.
- `lives::theorem_lives`: the claim over any number of lives; `example.rs` is a program over three.
- `db::theorem(&db)`: the claim, between calls, about `device(&db)`. `lemma_power_in_call`, `lemma_power_in_commit`: inside one. `lemma_reopened`: from any of them to
  `open`'s precondition, and what `open` returns.
- `sql::SqlMap::new(&mut db, t)`: transaction `t` as `db_query::map::OrderedMap`.

After `Err(Io)` the database is dead: drop it and `open` again, on a file handle that reads the drive (`docs/db/TRUSTED.md`, the adapter).

`tests/crash.rs` runs the compiled code: power cuts at random device operations, during recovery too, with torn and reordered writes;
conflicts; and real files through `db-disk-file`.
