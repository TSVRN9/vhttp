# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file that `open` checks
whole. `dbkv::api` and `dbkv::shared` (with `db/guard`) are that for plain Rust and threads. `dbkv::session` is a SQL database on it:
connections, BEGIN, COMMIT, ROLLBACK, secondary indexes, `Sql::theorem`.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | who | files | interface it fills |
|---|---|---|---|---|
| now | `costs` (reads, and the device calls of a commit, done; the write buffers), integration | `phase-db-lead` | `db/spec`, `db/txn`, `db/pager`, `db/kvdb/src/{db,lives,example,session}.rs` | bounds in the `ensures` |
| now | `adversary` | `phase-db-adversary` | `docs/db/reviews/` | none |
| next | `shell-and-bench` | | `db/cli` | the outside |
| next | `page-table`, then `group-commit`; `block-loss-premise` | | `db/pager/src/*`, `db/disk/src/*` | contracts kept |

Done: `sql-executor`, `secondary-indexes` (`phase-db-exec`), `checked-api`, `threads` (`phase-db-api`), `one-file`, `page-table`,
`group-commit` (`phase-db-onefile`), `open-any-file`, `large-values` (`phase-db-open`), `sql-session` (`phase-db-lead`). The review of
the statements (`reviews/spec.md`) is answered; `open-questions.md` has what only the owner can decide. New for whoever builds on it:
`Kv::append` and `Kv::sync` instead of `apply`, `TxnDb::waiting`, and `Sql::torn` (the last commit may be lost when its flush failed).
