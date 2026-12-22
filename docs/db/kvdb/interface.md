# The database (db/kvdb, crate dbkv): interface

`db::Db<D>` is `TxnDb<Mvcc<TreeKv<D>>>`: the calls are those of `docs/db/txn/interface.md`. `D` is the device, one file.

- `db::create(dev, log)`: an empty database on a fresh device, with a log of `log` blocks, at least 5, and two flushes a commit; `create_as` takes the number. A few blocks must be left for pages; the
  log's size bounds a commit (at most 4104 bytes a page). A crash before it returns can leave anything, which `open` would refuse: create
  with `db_disk_file::Draft`, which has a temporary name, then `publish` it. Where the file has its name, there is a database.
- `db::open(dev)`: the database a crash or an orderly end left; of any other bytes an error, or the database they happen to be
  (`../pager/interface.md`, "Opening any file"). No precondition. Reads every page in use, and writes back what came from the page file.
- `db::open_known(dev)`: the same for a caller that has proved the device holds a database; reads the header, the log, the tables of tables and page 0, in at most `store::open_calls` writes and flushes.
- On `Err`, either gives the device back (`NotOpened { why, dev }`): close it and open afresh. A crash after it is no worse than the one before.
- `db::theorem(&db)`: the claim, between calls, about `device(&db)`: whatever a crash makes of it can be opened, to a state the history explains.
  `lemma_power_in_call`, `lemma_power_in_commit`: inside one. `lemma_reopened`: from any of them to `open_known`'s precondition, and what
  either `open` returns.
- `lives::theorem_lives`: the claim over any number of lives; `example.rs` is a program over three.
- `session::Sql`: the SQL database. `create`, `open`, `connect`, `run(connection, text, parameters)`; `Sql::theorem` is the claim.
  How to use it, with a program: `../README.md`.
  - `set_limit(connection, bytes)`: how much a transaction may keep for its COMMIT (`weight`), 64 MiB at first. One that only read passes it freely and then keeps nothing; one that wrote gets
    `Fail::Limit` exactly when statement and answer would pass it. `false`, and no change, if the open transaction keeps more already.
  - What an error means is `Sql::because`: `Full` (no page or no number left), `TooBig` (`rel::too_long`: the statement as `sem` has it makes a database with an entry too long for the store;
    for a COMMIT `rel::some_too_long`; or `refused`: the writes do not fit), all others the device. `Conflict` only if the transaction wrote (`script::did_write`) and an answer changed.
  - What a call costs is `priced`: each statement at most `text::costs`, a COMMIT each of its statements once more and nothing if it only read.
- When a commit returns `Full`: close the database, `FileDisk::grow`, open again (`../pager/interface.md`, "A longer file").
- `sql::SqlMap::new(&mut db, t)`: transaction `t` as `db_query::map::OrderedMap`.

After `Err(Io)` the database is dead: drop it and `open` again, on a file handle that reads the drive (`docs/db/TRUSTED.md`, the adapter).

`tests/crash.rs` runs the compiled code: power cuts at random device operations, during recovery too, with torn and reordered writes;
conflicts; and real files through `db-disk-file`. `tests/any.rs`: `open` on noise, swapped devices, flipped bits and blocks moved between databases.
