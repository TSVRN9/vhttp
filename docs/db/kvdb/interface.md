# The database (db/kvdb, crate dbkv): interface

`db::Db<L, P>` is `TxnDb<Mvcc<TreeKv<L, P>>>`: the calls are those of `docs/db/txn/interface.md`. `L` is the log's device, `P` the pages'.

- `db::create(log, file)`: an empty database on two fresh devices. The page device needs at least a few blocks; the log's size
  bounds a commit (one 4100-byte entry a page).
- `db::open(log, file)`: the database a crash or an orderly end left; of any other bytes an error, or the database they happen to be
  (`../pager/interface.md`, "Opening any file"). No precondition. Reads every page in use.
- `db::open_known(log, file)`: the same for a caller that has proved the devices hold a database; reads the log and page 0.
- `db::theorem(&db)`: the claim, between calls. `lemma_power_in_call`, `lemma_power_in_commit`: inside one. `lemma_reopened`: from any of them to
  `open_known`'s precondition, and what either `open` returns.
- `sql::SqlMap::new(&mut db, t)`: transaction `t` as `db_query::map::OrderedMap`.

After `Err(Io)` the database is dead: drop it and `open` again, on a file handle that reads the drive (`docs/db/TRUSTED.md`, the adapter).

`tests/crash.rs` runs the compiled code: power cuts at random device operations, during recovery too, with torn and reordered writes;
conflicts; and real files through `db-disk-file`. `tests/any.rs`: `open` on noise, swapped devices, flipped bits and blocks moved between databases.
