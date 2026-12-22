# The database (db/kvdb, crate dbkv): interface

`db::Db<D>` is `TxnDb<Mvcc<TreeKv<D>>>`: the calls are those of `docs/db/txn/interface.md`. `D` is the device, one file.

- `db::create(dev, log)`: an empty database on a fresh device, with a log of `log` blocks. A few blocks must be left for pages; the log's size
  bounds a commit (one 4100-byte entry a page).
- `db::open(dev)`: the database a crash or an orderly end left; of any other bytes an error, or the database they happen to be
  (`../pager/interface.md`, "Opening any file"). No precondition. Reads every page in use.
- `db::open_known(dev)`: the same for a caller that has proved the device holds a database; reads the header, the log and page 0.
- `db::theorem(&db)`: the claim, between calls, about `device(&db)`: whatever a crash makes of it can be opened, to a state the history explains. `lemma_power_in_call`, `lemma_power_in_commit`: inside one. `lemma_reopened`: from any of them to
  `open_known`'s precondition, and what either `open` returns.
- `sql::SqlMap::new(&mut db, t)`: transaction `t` as `db_query::map::OrderedMap`.

After `Err(Io)` the database is dead: drop it and `open` again, on a file handle that reads the drive (`docs/db/TRUSTED.md`, the adapter).

`tests/crash.rs` runs the compiled code: power cuts at random device operations, during recovery too, with torn and reordered writes;
conflicts; and real files through `db-disk-file`. `tests/any.rs`: `open` on noise, swapped devices, flipped bits and blocks moved between databases.
