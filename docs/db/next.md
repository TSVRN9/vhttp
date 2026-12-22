# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file that `open` checks
whole. `dbkv::api` and `dbkv::shared` (with `db/guard`) are that for plain Rust and threads. `dbkv::session` is a SQL database on it:
connections, BEGIN, COMMIT, ROLLBACK, secondary indexes, `Sql::theorem`.

What is left, and who has it:

| area | plan |
|---|---|
| the engine: `db/kvdb`, `db/txn`, `db/btree`, `db/disk`, `db/pager`, `db/guard`, `db/cli` | `engine.md`, kept by `phase-db-engine` |
| the SQL: `db/query` | `query/plan.md`, kept by `phase-db-sql3` |
| attacks on the whole | `reviews/`, by `phase-db-adversary2`; answers in `reviews/answers.md` |
| what only the owner can decide | `open-questions.md` |

The tasks of before, by name, are written out in `architecture.md`; all that were listed here are done. The format of a file is named in `dbpager::refused::FORMAT` (`vdbfile5`); older files are refused.

For whoever builds on it:

- A session or a tool on SQL needs `dbkv::session::Sql` for one thread, `dbkv::session::many::Many` with a `Gate` for more, or in plain Rust `db_guard::sql::Sql`. On keys and values: `dbkv::api::Database`,
  `dbkv::shared::Shared`, `db_guard::Db`.
- `Kv::append` gives `Appended { flushed, olds }` and `Kv::sync` flushes; `TxnDb::waiting` counts what a crash may take back, `TxnDb::leaves` says what it may leave, `Sql::late` counts transactions of the log. Every
  `Err` of `Kv` and `TxnDb` has a cause (`faulty()`, `fits()`, `has_room(t)`, or the device is `lent()`).
- An `OrderedMap` needs `chunk`, the entries one descent finds. A step of a `Cursor` counts as one read in `Meter`, searched or not. The entries that a `Cursor` read ahead (256 at most, and at most 4 more than
  were asked for) are read as far as conflicts go, also when the statement stops before them.
