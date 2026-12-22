# The database (db/kvdb, crate dbkv): interface

`db::Db<D>` is `TxnDb<Mvcc<TreeKv<D>>>`: the calls are those of `docs/db/txn/interface.md`. `D` is the device, one file.

- `db::create(dev, log)`: an empty database on a fresh device, with a log of `log` blocks, at least 5. A few blocks must be left for pages; the
  log's size bounds a commit (one 4100-byte entry a page). A crash before it returns can leave anything, which `open` would refuse: create
  under a temporary name, then `FileDisk::publish` the file. Where the file has its name, there is a database.
- `db::open(dev)`: the database a crash or an orderly end left; of any other bytes an error, or the database they happen to be
  (`../pager/interface.md`, "Opening any file"). No precondition. Reads every page in use, and writes back what came from the page file.
- `db::open_known(dev)`: the same for a caller that has proved the device holds a database; reads the header, the log, the tables (0.8 % of the file) and page 0.
- On `Err`, either gives the device back (`NotOpened { why, dev }`): close it and open afresh. A crash after it is no worse than the one before.
- `db::theorem(&db)`: the claim, between calls, about `device(&db)`: whatever a crash makes of it can be opened, to a state the history explains.
  `lemma_power_in_call`, `lemma_power_in_commit`: inside one. `lemma_reopened`: from any of them to `open_known`'s precondition, and what
  either `open` returns.
- `lives::theorem_lives`: the claim over any number of lives; `example.rs` is a program over three.
- `session::Sql`: the SQL database. `create`, `open`, `connect`, `run(connection, text, parameters)`; `Sql::theorem` is the claim.
- When a commit returns `Full`: close the database, `FileDisk::grow`, open again (`../pager/interface.md`, "A longer file").
- `sql::SqlMap::new(&mut db, t)`: transaction `t` as `db_query::map::OrderedMap`.

After `Err(Io)` the database is dead: drop it and `open` again, on a file handle that reads the drive (`docs/db/TRUSTED.md`, the adapter).

`tests/crash.rs` runs the compiled code: power cuts at random device operations, during recovery too, with torn and reordered writes;
conflicts; and real files through `db-disk-file`. `tests/any.rs`: `open` on noise, swapped devices, flipped bits and blocks moved between databases.
