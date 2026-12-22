# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file that `open` checks
whole. `dbkv::api` and `dbkv::shared` (with `db/guard`) are that for plain Rust and threads. `dbkv::session` is a SQL database on it:
connections, BEGIN, COMMIT, ROLLBACK, secondary indexes, `Sql::theorem`.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | who | files | interface it fills |
|---|---|---|---|---|
| now | integration | `phase-db-lead` | `db/spec`, `db/txn`, `db/pager/src/{pager,redo}.rs`, `db/kvdb`, `db/guard` | what `reviews/answers.md` calls open and gives to nobody |
| now | recovery rewrites each page the log covers; detection of damage beyond premise 4; the device's size in the header (`open-questions.md`, 1, 2, 4) | `phase-db-onefile` | `db/disk`, `db/pager/src/{duo,vol,table,cache,grow}.rs` | contracts kept, premises used fewer |
| done | `shell-and-bench`, the stress run | `phase-db-shell` | `db/cli` | the outside; run `db-stress` after a change to anything below it |
| now | work bounds (`ce8ae098`, not merged: `entries::lemma_unstore_row` is over the ceiling on seed 2), `UNIQUE`, long index entries, `DROP TABLE` in one walk, `ORDER BY 1` and chains of comparisons refused (`stress.md`, F2, F3) | `phase-db-sql2` | `db/query` | |
| now | `adversary` | `phase-db-adversary` | `docs/db/reviews/` | none |
| next | rows without a descent each, search in a page's bytes, one lookup less in `Mvcc::before` (`bench.md`, 1 and 2) | | `db/btree/src/node.rs`, `db/spec`, `db/txn`, `db/query/src/map.rs` | a cursor or batches in `Kv`, `VersionedStore`, `OrderedMap` |
| next | a savepoint for a statement that fails (`stress.md`, F1); fewer conflicts between writers (`reviews/session.md`, Q1) | | `db/txn`, `db/kvdb/src/session.rs` | |
| next | `block-loss-premise` | | `db/pager/src/*`, `db/disk/src/*` | contracts kept |

Done: `sql-executor`, `secondary-indexes` (`phase-db-exec`), `checked-api`, `threads` (`phase-db-api`), `one-file`, `page-table`,
`group-commit` (`phase-db-onefile`), `open-any-file`, `large-values` (`phase-db-open`), `sql-session`, `costs` (`phase-db-lead`). The review of
the statements (`reviews/spec.md`) is answered, the others in `reviews/answers.md`; `open-questions.md` has what only the owner can decide.

New for whoever merges: `Kv::append` and `Kv::sync` instead of `apply`, `TxnDb::waiting`, `Sql::torn`; every `Err` of `Kv` and `TxnDb` has a cause
(`faulty()`, `fits()`, `has_room(t)`); `Kv::chunk`, the entries one descent finds; `Vol::log_use`, how full the log is.

Two merges of `phase-db-onefile` 30286a93 with the lead exist: the lead's (`6da023be`, passed 5 seeds, pushed) and `e3b7c187`, which has reads that may disagree after a crash
(`Media::loose`, `open-questions.md`, 1) on top and does not say what it passed. `phase-db-onefile` takes the lead first: where both merged the same thing keep the
lead's (`why`, `harmless`, `LogUse`), and put `loose` on it.
