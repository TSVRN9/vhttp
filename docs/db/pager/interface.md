# Pager (db/pager, crate dbpager): interface

Everything below is implemented and proved; the contracts are in the source.

## Above: `kv::TreeKv<L: Disk, P: Disk>`, which implements `dbspec::seams::Kv`

| call | what |
|---|---|
| `create(log, file)` | an empty map on two fresh devices; a crash before it returns can leave anything |
| `open(log, file)` | needs `!recovers_to(m).contains(None)` for the devices' present state `m`; returns one of the maps in `recovers_to(m)`; `Err(NotOpened)` has the devices and every state they were in, none worse than `m` |
| `get`, `scan`, `seek` | `Kv`'s; `Err(Read)` or `Err(Corrupt)` when a page cannot be read, with nothing changed |
| `apply(batch)` | all or nothing, also across a crash. `Err(Io)`: the handle is dead; other errors changed nothing: `TooBig` (an entry over 1018 bytes, a key over the tree's `MAX_KEY`, or a batch the log cannot hold), `Full` (no free page), `Read`, `Corrupt` |

`past()` lists the states the two devices went through (`duo::Moment`) and `hist()` is `recovers_to` of each. `lemma_restart`: a second
crash before anything was written leads nowhere new.

## Below

`db_disk::wal::Wal` on the log device, `db_disk::page::PageStore` on the page device, `dbtree::btree::BTree` on this crate's `Pager`.

## Inside

| module | what |
|---|---|
| `duo` | the two devices; the only code that touches them. Each call moves one and records every moment of the pair |
| `redo` | the log record: pages by number; what replaying records does |
| `vol` | atomic batches of whole pages: a commit is one log record and a sync; the page file is written only at a checkpoint, from the log |
| `pager` | one transaction's write buffer, page allocator, commit, rollback; the tree's `PageStore`. `Reader`: the same, read only |
| `kv` | the tree on it; `is_db`: the pages are a database and none is lost |

Page 0: head of the free list, high-water mark, tree root (8 bytes each, little endian), zeros. A free page: number of the next free
page (0: none), zeros. Log record: for each page, its number (8) and contents (4092).

Costs now: memory for every page number of the file (`Vol::over`, `Pager::dirty`) and for every page in the log; a read of a page not in the
log goes to the device each time. See `page-table` in `../architecture.md`.
