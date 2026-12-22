# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file that `open` checks
whole. `dbkv::api` and `dbkv::shared` (with `db/guard`) are that for plain Rust and threads. `dbkv::session` is a SQL database on it:
connections, BEGIN, COMMIT, ROLLBACK, secondary indexes, `Sql::theorem`.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | who | files | interface it fills |
|---|---|---|---|---|
| now | integration | `phase-db-lead` | `db/spec`, `db/txn`, `db/pager/src/{pager,redo}.rs`, `db/kvdb`, `db/guard` | what `reviews/answers.md` calls open and gives to nobody |
| now | old and lost blocks refused, the last of the log noticed when it is lost (`open-questions.md`, 4 and "Old blocks"); the device's size in the header (2) | `phase-db-onefile` | `db/disk`, `db/pager/src/{duo,vol,table,cache,grow}.rs` | contracts kept, premises used fewer |
| done | `shell-and-bench`, the stress run | `phase-db-shell` | `db/cli` | the outside; run `db-stress` after a change to anything below it |
| now | work bounds, `UNIQUE`, long index entries (pushed, no sha named as passing 5 seeds yet), `ORDER BY 1` and chains of comparisons refused (`stress.md`, F2, F3) | `phase-db-sql2` | `db/query` but `store.rs`, `map.rs` | |
| done | `adversary` | `phase-db-adversary` | `docs/db/reviews/` | none |
| now | rows without a descent each, `DROP TABLE` in one walk, search in a page's bytes, one lookup less in `Mvcc::before` (`bench.md`, 1 and 2) | `phase-db-cursor` | `db/btree`, `db/spec`, the read path of `db/txn/src/mvcc.rs`, `db/query/src/{store,map}.rs` | `OrderedMap::chunk` |
| next | `block-loss-premise` | | `db/pager/src/*`, `db/disk/src/*` | contracts kept |

Done: `sql-executor`, `secondary-indexes` (`phase-db-exec`), `checked-api`, `threads` (`phase-db-api`), `one-file`, `page-table`,
`group-commit` (`phase-db-onefile`), `open-any-file`, `large-values` (`phase-db-open`), `sql-session`, `costs` (`phase-db-lead`). The review of
the statements (`reviews/spec.md`) is answered, the others in `reviews/answers.md`; `open-questions.md` has what only the owner can decide.

Recovery writes back what the log covers and needs no two reads to agree (`Media::loose`); a block in the wrong place is refused
(`dbpager::place`). Both by `phase-db-onefile`. The format is `vdbfile2`, and older files are refused.

New for whoever merges: `Kv::append` and `Kv::sync` instead of `apply`, `TxnDb::waiting`, `Sql::torn`; every `Err` of `Kv` and `TxnDb` has a cause
(`faulty()`, `fits()`, `has_room(t)`); `Kv::chunk`, the entries one descent finds; `Pager::room`, how full the log is.

`phase-db-sql2` (`ca8f7fce`) and `phase-db-cursor` (`2973536a`) each merge with the lead without a conflict, but not with each other: `change`, `entries`, `index`, `ixscan`,
`lib`, `scan`, `store` of `db/query`. Whoever finishes second merges the other before it names a sha. Then `cost.rs` has to count what `chunk` reads.
