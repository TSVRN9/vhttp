# Pager (db/pager, crate dbpager): interface

Everything below is implemented and proved; the contracts are in the source.

## Above: `kv::TreeKv<L: Disk, P: Disk>`, which implements `dbspec::seams::Kv`

| call | what |
|---|---|
| `create(log, file)` | an empty map on two fresh devices; a crash before it returns can leave anything |
| `open(log, file)` | no precondition. A database, or an error; see below. Reads every page in use |
| `open_known(log, file)` | needs `!recovers_to(m).contains(None)` for the devices' present state `m`; returns one of the maps in `recovers_to(m)`. Reads the log and page 0 |
| `get`, `scan`, `seek` | `Kv`'s; `Err(Read)` or `Err(Corrupt)` when a page cannot be read, with nothing changed |
| `apply(batch)` | all or nothing, also across a crash. `Err(Io)`: the handle is dead; other errors changed nothing: `TooBig` (a key over 511 bytes, a value over 2^30, or a batch the log cannot hold: each page it changes takes 4100 bytes there, and a value of `n` bytes changes `n / 4084` of them), `Full` (no free page), `Read`, `Corrupt` |

`past()` lists the states the two devices went through (`duo::Moment`) and `hist()` is `recovers_to` of each. `lemma_restart`: a second
crash before anything was written leads nowhere new.

### Opening any file

Write `m` for the state the devices are in, `s = recovers_to(m)`: what a crash now could leave, `None` for "no database".

- `Ok(k)`: `k.wf()`, so everything proved of a database holds of it from here on, whatever the bytes were. If the devices do not fail, or if
  they held a database for certain (`None` not in `s`), `k`'s map is in `s`. In the second case no crash while it ran could add an outcome.
- `Err`: a device may fail, or `None` is in `s` (the bytes are not a database this code left), or the log has under 3 blocks, or the file
  has more pages than memory has addresses. So a database is never refused, except by a failing device.
- After an `Err` on bytes that were not a database nothing is said of what is on the devices: the check may have written pages back (next point).

How: page 0 and the free list (`check::allocator`), then the tree and its long values (`dbtree::big::check`), each page taken once out of the set in use; at the
end none may be left over. Before a page of the file is looked at it is **written back through the log** (`Vol::settle`). The reason is the
disk premise: a block that this code did not seal may read as valid now, by damage of 4 bytes, and differently later; once
written by us and flushed, what it reads as is proved. On a database it changes no byte of any page. It costs a write per page in use that
is not in the log, which is why `open_known` exists.

Alternatives not taken: a flag "closed properly" to skip the check (trusts the file to be honest), checking pages when first read (then every
`get` can find the database broken, and `Kv::view` has no meaning until all are read).

## Below

`db_disk::wal::Wal` on the log device, `db_disk::page::PageStore` on the page device, `dbtree::big::BigTree` on this crate's `Pager`.

## Inside

| module | what |
|---|---|
| `duo` | the two devices; the only code that touches them. Each call moves one and records every moment of the pair |
| `redo` | the log record: pages by number; what replaying records does |
| `check` | page 0 and the free list of a file of unknown content |
| `vol` | atomic batches of whole pages: a commit is one log record and a sync; the page file is written only at a checkpoint, from the log |
| `pager` | one transaction's write buffer, page allocator, commit, rollback; the tree's `PageStore`. `Reader`: the same, read only |
| `kv` | the tree on it; `is_db`: the pages are a database and none is lost |

Page 0: head of the free list, high-water mark, tree root (8 bytes each, little endian), zeros. A free page: number of the next free
page (0: none), zeros. Log record: for each page, its number (8) and contents (4092).

Costs now: memory for every page number of the file (`Vol::over`, `Pager::dirty`) and for every page in the log; a read of a page not in the
log goes to the device each time. See `page-table` in `../architecture.md`.
