# Pager (db/pager, crate dbpager): interface

Everything below is implemented and proved; the contracts are in the source.

## Above: `kv::TreeKv<D: Disk>`, which implements `dbspec::seams::Kv`

| call | what |
|---|---|
| `create(dev, log)` | an empty map on a fresh device, `log` blocks of which are the log; a crash before it returns can leave anything |
| `open(dev)` | needs `!recovers_to(m).contains(None)` for the device's present state `m`; returns one of the maps in `recovers_to(m)`; `Err(NotOpened)` has the device, in no state worse than `m` since |
| `get`, `scan`, `seek` | `Kv`'s; `Err(Read)` or `Err(Corrupt)` when a page cannot be read, with nothing changed |
| `apply(batch)` | all or nothing, also across a crash. `Err(Io)`: the handle is dead; other errors changed nothing: `TooBig` (an entry over 1018 bytes, a key over the tree's `MAX_KEY`, or a batch the log cannot hold), `Full` (no free page), `Read`, `Corrupt` |

`dev()` is the device; `hist()` is `recovers_to` of each state in its `trace`. `lemma_restart`: a second
crash before anything was written leads nowhere new.

## Below

`db_disk::wal::Wal` and `db_disk::page::PageStore` on parts of the device, `dbtree::btree::BTree` on this crate's `Pager`.

## Inside

| module | what |
|---|---|
| `duo` | the file: block 0 a header, then the log, then the pages. The only code that touches the device. Each call says what a crash inside it leaves of the three |
| `redo` | the log record: pages by number; what replaying records does |
| `vol` | atomic batches of whole pages: a commit is one log record and a sync; the page file is written only at a checkpoint, from the log |
| `pager` | one transaction's write buffer, page allocator, commit, rollback; the tree's `PageStore`. `Reader`: the same, read only |
| `kv` | the tree on it; `is_db`: the pages are a database and none is lost |

Block 0 is a sealed page: `vdbfile1`, the log's length in blocks (8 bytes, little endian), zeros. It is written once, last thing in `create`; `open`
writes the same bytes back. Page numbers count from the first block after the log.

Page 0: head of the free list, high-water mark, tree root (8 bytes each, little endian), zeros. A free page: number of the next free
page (0: none), zeros. Log record: for each page, its number (8) and contents (4092).

Costs now: memory for every page number of the file (`Vol::over`, `Pager::dirty`) and for every page in the log; a read of a page not in the
log goes to the device each time. See `page-table` in `../architecture.md`.
