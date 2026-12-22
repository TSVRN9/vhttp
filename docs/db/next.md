# Next: from here to a usable database

Where it stands: disk, log, tree, pager, transactions and their composition are proved. `db/kvdb` is an embedded key-value database with
strictly serializable transactions, crash-safe down to the disk premise by one theorem (`dbkv::db::theorem`), in one file that `open` checks
whole. `dbkv::api` and `dbkv::shared` (with `db/guard`) are that for plain Rust and threads. `dbkv::session` is a SQL database on it:
connections, BEGIN, COMMIT, ROLLBACK, secondary indexes, `Sql::theorem`.

Each task is written out in `architecture.md` under its name; that section is what to hand over.

| order | task | who | files | interface it fills |
|---|---|---|---|---|
| now | integration | `phase-db-lead2` | `db/btree`, `db/spec`, `db/txn`, `db/kvdb`, `db/guard`, `db/cli` | what `reviews/answers.md` calls open and gives to nobody |
| now | old and lost blocks refused, the last of the log noticed when it is lost (`open-questions.md`, 4 and "Old blocks"); the device's size in the header (2) | `phase-db-onefile` | `db/disk`, `db/pager/src/{duo,vol,table,cache,grow}.rs` | contracts kept, premises used fewer |
| done | `shell-and-bench`, the stress run | `phase-db-shell` | `db/cli` | the outside; run `db-stress` after a change to anything below it |
| now | `ORDER BY 1` and chains of comparisons refused (`stress.md`, F2, F3) | `phase-db-sql2` | `db/query` but `store.rs`, `map.rs` | |
| done | `adversary` | `phase-db-adversary` | `docs/db/reviews/` | none |
| done | rows without a descent each, `DROP TABLE` in one walk, search in a page's bytes, no lookup in `Mvcc` before a write (`bench.md`) | `phase-db-cursor` | `db/btree`, `db/spec`, `db/txn`, `db/query` | `OrderedMap::chunk`, `cursor::Cursor`, `Kv::append` returns `Appended` |
| next | `block-loss-premise` | | `db/pager/src/*`, `db/disk/src/*` | contracts kept |

Done: `sql-executor`, `secondary-indexes` (`phase-db-exec`), `checked-api`, `threads` (`phase-db-api`), `one-file`, `page-table`,
`group-commit` (`phase-db-onefile`), `open-any-file`, `large-values` (`phase-db-open`), `sql-session`, `costs` (`phase-db-lead`). The review of
the statements (`reviews/spec.md`) is answered, the others in `reviews/answers.md`; `open-questions.md` has what only the owner can decide.

Recovery writes back what the log covers and needs no two reads to agree (`Media::loose`); a block in the wrong place is refused
(`dbpager::place`). Both by `phase-db-onefile`. The format is `vdbfile2`, and older files are refused.

New for whoever merges: `Kv::append` and `Kv::sync` instead of `apply`, `TxnDb::waiting`, `Sql::torn`; every `Err` of `Kv` and `TxnDb` has a cause
(`faulty()`, `fits()`, `has_room(t)`); `Kv::chunk`, the entries one descent finds; `Pager::room`, how full the log is.

`phase-db-cursor` has the lead up to `95db10c5` in it, so the lead merges it without a conflict. For whoever builds on it: `Kv` has `chunk` for `seek` (`Outline`: a long value is only
marked), and `append` gives `Appended { flushed, olds }`; an `OrderedMap` needs `chunk`; `store::next_row` takes a `Cursor`. A step of a `Cursor` counts as one read
in `Meter`, searched or not, so the bounds of `cost.rs` stand as they were and now are above the searches made. `seek` of `OrderedMap` is used once, in `uniq.rs`.

Left by it: the contract of `OrderedMap` bounds the calls and not the pages of a walk (`TxnDb::chunk` has them since). The entries that a `Cursor` read ahead (256 at most, and at most 4 more than were asked for) are read as
far as conflicts go, also when the statement stops before them.
