# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file that `open` checks
whole. `dbkv::api` and `dbkv::shared` (with `db/guard`) are that for plain Rust and threads. `dbkv::session` is a SQL database on it:
connections, BEGIN, COMMIT, ROLLBACK, secondary indexes, `Sql::theorem`.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | who | files | interface it fills |
|---|---|---|---|---|
| now | integration; the errors' causes above `TxnDb`; the review's findings for it | `phase-db-lead` | `db/spec`, `db/txn`, `db/pager/src/{pager,redo}.rs`, `db/kvdb/src/{db,lives,example,past,session}.rs` | bounds and causes in the `ensures` |
| now | recovery rewrites each page the log covers; detection of damage beyond premise 4; the device's size in the header (`open-questions.md`, 1, 2, 4) | `phase-db-onefile` | `db/disk`, `db/pager/src/{duo,vol,table,cache,grow}.rs` | contracts kept, premises used fewer |
| now | `shell-and-bench` | `phase-db-shell` | `db/cli` | the outside |
| now | work bounds, `UNIQUE`, long index entries | `phase-db-sql2` | `db/query` | |
| now | `adversary` | `phase-db-adversary` | `docs/db/reviews/` | none |
| next | `block-loss-premise` | | `db/pager/src/*`, `db/disk/src/*` | contracts kept |

Done: `sql-executor`, `secondary-indexes` (`phase-db-exec`), `checked-api`, `threads` (`phase-db-api`), `one-file`, `page-table`,
`group-commit` (`phase-db-onefile`), `open-any-file`, `large-values` (`phase-db-open`), `sql-session`, `costs` (`phase-db-lead`). The review of
the statements (`reviews/spec.md`) is answered; `open-questions.md` has what only the owner can decide.

New for whoever merges: `Kv::append` and `Kv::sync` instead of `apply`, `TxnDb::waiting`, `Sql::torn`; every `Err` of `Kv` and `TxnDb` has a cause
(`faulty()`, `fits()`, `has_room(t)`); `Kv::chunk`, the entries one descent finds; `Vol::log_use`, how full the log is.
