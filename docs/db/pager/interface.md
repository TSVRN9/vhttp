# Pager (db/pager, crate dbpager): interface

Everything below is implemented and proved; the contracts are in the source.

## Above: `kv::TreeKv<D: Disk>`, which implements `dbspec::seams::Kv`

| call | what |
|---|---|
| `create(dev, log)` | an empty map on a fresh device, with a log that holds batches of `log - 1` blocks, 5 <= `log` <= 1,000,000 (`vol::blocks_for(log, pages)`: how large the device must be); a crash before it returns can leave anything |
| `open(dev)` | no precondition. A database, or an error with the device (`NotOpened`); see below. Reads every page in use |
| `open_known(dev)` | needs `!recovers_to(m).contains(None)` for the device's present state `m`; returns one of the maps in `recovers_to(m)`; an error only if the device failed, with the device, in no state worse than `m` since. Reads the header, the log, the tables of tables and page 0, and writes the log anew; the tables too if the device is longer than it was. At most `store::open_calls` writes and flushes |
| `get`, `scan`, `chunk` | `Kv`'s; `Err(Read)` or `Err(Corrupt)` when a page cannot be read, with nothing changed |
| `check(from, n)` | a step of a scrub: pages in use and their tables, read from the device past both caches; what is damaged, and how many pages only the log has (`Vol::check`) |
| `append(batch)` | all or nothing, visible at once. A crash returns to `synced()` as before; only when the log has no room for the batch are those before it made durable first (`flushed`). `olds` are the values it replaced, one for each write. `Err(Io)`: the handle is dead; other errors changed nothing: `TooBig` (a key over 511 bytes, a value over 2^30, or a batch the log cannot hold: each page it changes takes 4100 bytes there, and a value of `n` bytes changes `n / 4084` of them), `Full` (no free page), `Read`, `Corrupt` |
| `sync()` | makes every batch durable at once: a crash inside it returns to `synced()` or `view()`. Costs nothing when nothing waits. `Err(Io)`: the handle is dead |

`dev()` is the device; `hist()` is `recovers_to` of each state in its `trace`. `lemma_restart`: a second
crash before anything was written leads nowhere new.

### Opening any file

Write `m` for the state the device is in, `s = recovers_to(m)`: what a crash now could leave, `None` for "no database".

- `Ok(k)`: `k.wf()`, so everything proved of a database holds of it from here on, whatever the bytes were. If the device does not fail, or if
  it held a database for certain (`None` not in `s`), `k`'s map is in `s`. In the second case no crash while it ran could add an outcome.
- `Err`: the device may fail, or `None` is in `s` (the bytes are not a database this code left), or the file
  has more pages than memory has addresses. So a database is never refused, except by a failing device.
- After an `Err` on bytes that were not a database nothing is said of what is on the device: the check may have written pages back (next point).

How: page 0 and the free list (`check::allocator`), then the tree and its long values (`dbtree::big::check`), each page taken once out of the set in use; at the
end none may be left over. Before a page not in the log is looked at it is **written back through the log** (`Vol::settle`). The reason is the
disk premise: a block that was in flight at a crash may be read differently each time, and one that this code did not seal may read as valid
now, by damage of 4 bytes, and not later; once
written by us and flushed, what it reads as is proved. On a database it changes no byte of any page. It costs a write per page in use that
is not in the log, which is why `open_known` exists.

Alternatives not taken: a flag "closed properly" to skip the check (trusts the file to be honest), checking pages when first read (then every
`get` can find the database broken, and `Kv::view` has no meaning until all are read).

## One flush a commit, or two

A database is created with one of two logs (`db_disk::either::Flushes`), for ever: `dbkv::kind::theorem_kind`, over any number of crashes, openings that fail and a file made longer. (Not: a crash before `create_as` has returned; a device that may fail and was not sure to recover.) `Two`, the default, is `Journal`: a commit is two flushes. `One` is `Ring`: a commit is one. Byte 17 of block 0 says which: 0
or 1. It was zero before there was a choice, so such files are `Two`, byte for byte (`duo::lemma_head_two`), and the format keeps its name. A program from before there was a choice calls a file of `One` damaged in block 0 (it wants zeros there) and leaves it alone. Any other value is refused by name (`Refused::Flushes`).

`db_disk::either::Either` is one log or the other, with the calls and names both have, and `duo::Duo` holds one. What recovery makes of a log is said of a kind and an image (`either_good`, `either_reads`); the kind of an image is
what its block 0 says (`duo::flushes_in`), so everything over `duo` speaks of images as before.

What depends on the kind `k`, and is said with it:

| what | `Two` | `One` |
|---|---|---|
| bytes in a block of the log, `k.load()` | 4076 | 3509 |
| a sync of `b` bytes, at most (`vol::sync_calls(k, b)`) | their blocks and 4 | their blocks and 1 |
| an open, beside what both do (`store::found_calls(k, cap)`) | 8 | 6 and each block of both logs |
| a lost write of the log's end (`Vol::lemma_lost`) | loses nothing | **nothing is promised**: the lemma requires `flushes() is Two` |

- The logs of a kind have the same number of blocks (`log - 1` for batches) on a device of the same size. A block of `One` holds less, so the largest batch is 14 % smaller.
- `Room` has the kind, and `takes`, `queued`, `append_calls`, `sync_calls`, `settle_calls`, `open_calls`, `checked_calls` take it. With `Two` each is what it was.
- `gave_up`, of an open that failed, allows the calls of `One` only for a device whose block 0 may be read as `One`, or one that may fail and held no database for certain (`duo::may_be_one`).
- An open of `One` writes the whole of its log, which has the room of both logs of `Two`, once, as `Ring::open` must; not the pages. That is 8 MiB with a log of 4 MiB, however little is in it.
- **What a database of `One` does not promise.** On a drive that keeps the premises, everything `Two` does. On one that says a flush was done and lost a write: if it was a write of a batch, the commits from there on are gone, those before them
  are there, and `open` says nothing, or refuses the file as `Log`, if what lies behind cannot be a crash's. A lost write of a slot, the head of a new log, makes it refuse the file in every test (44 of 44), but that is not proved: the log alone may be read as an older one. If it was the write that lets in the new log at a checkpoint, all commits since
  that checkpoint are gone, until the next one, and `open` says nothing: 1021 of 3061 in a test with a log of 1024 blocks. A file that is refused, as `Shorter` too, may have had its log written anew by then, with the same contents. A lost write of a page is noticed as with `Two`.
- `create` keeps its signature and means `Two`; `create_as` takes the kind, in `TreeKv`, `dbkv::db`, `Database`, `Sql` and `db_guard::file::SqlFile`. A copy, a backup and a compaction have the kind of their source, by contract.

## Below

`db_disk::either::Either` (`Journal` or `Ring`) and `db_disk::page::PageStore` on parts of the device, `dbtree::big::BigTree` on this crate's `Pager`.

## Inside

| module | what |
|---|---|
| `duo` | the file: block 0 a header, then the log, then the pages. The only code that touches the device. Each call says what a crash inside it leaves of the three |
| `tree` | which version of each page counts: the tables, where they are, and why an old block is refused (`disk/design.md`, "Old blocks and lost writes") |
| `update` | the tables in memory; what a checkpoint and `open` write of them |
| `store` | `duo` with its root and tables: numbered pages, a log of batches, what recovery makes of a device (`rec`), checkpoints |
| `reopen` | why a crash while a file is opened is harmless |
| `place` | what recovery makes of a file with a block that is old, or in the wrong place |
| `patch` | what makes one page into the next: pieces of the old one and new bytes |
| `redo` | the log record: pages by number; what replaying records does |
| `check` | page 0 and the free list of a file of unknown content |
| `vol` | atomic batches of whole pages: each is one log record, a sync writes those that wait; the page file is written only at a checkpoint, from the log |
| `table` | pages by number: a hash table |
| `cache` | the pages read last, 256 sets of 8, behind a lock |
| `grow` | a longer file is the same database |
| `refused` | why a device is not opened, and what each reason vouches for |
| `pager` | one transaction's write buffer, page allocator, commit, rollback; the tree's `PageStore`. `Reader`: the same, read only |
| `kv` | the tree on it; `is_db`: the pages are a database and none is lost |

Block 0 is a sealed page: `vdbfile5`, the name of the format of the whole file (whatever changes what an existing file means, the log included, changes the name), the length of both logs together in blocks (8 bytes, little endian), what the file was made for (1 byte: `k`, keys and values, or `t`, tables), the kind of the log (1 byte: 0 or 1), zeros. It is written once, last thing in `create`; `open`
writes the same bytes back. Then the logs, then groups of 512 blocks: 4 for tables, 508 pages. The first record of a log, the root: its generation (4), the
device's size in blocks (8), the first table (4092).

**Errors name what is damaged.** `DbError::Read` (the device gave nothing) and `Corrupt` (a wrong checksum, or an old version) carry a `Place`: a page, the table of 508 pages, the table of the
tables, or `Unsaid`. Proved up to `Vol::read`: a read of page `p` blames `p` or its table (`DbError::blames`); that the device returned bad bytes just then cannot be said, as reads leave no trace.
`NotOpened.why` is a `Refused`: `NotOurs`, `Format` (the last byte of the name in block 0), `Shorter` (both sizes), `Header`, `Log`, `Damaged` (a place and a kind), `Broken` (the free list or the tree does not go on at this
page, with every checksum right), `Io`, `TooBig`. Proved up to `api` and `Sql` (`refused::fair`): `Shorter` only if the device has fewer blocks than it names; `NotOurs` and `Format` only if block 0 can be read
so, or the device may fail. The others say where the open ended, and are not proved to be exact.

Pages from the high-water mark on mean nothing: `redo::trim` leaves them out of what a crash can leave.

Page 0: head of the free list, high-water mark, tree root (8 bytes each, little endian), zeros. A free page: number of the next free
page (0: none), zeros. Log record: for each page, its number (8) and contents (4092).

## Memory

- **Writes and flushes** are counted in the `ensures` of `append` and `sync` (`Room::append_calls`, `sync_calls`; `disk::calls`). An `append` makes none
  while the log has room for it. A `sync` makes one for each 4076 bytes that wait (3509 with `One`; the counts here are those of `Two`, the contracts have both), and four to end them; each batch waits as 4 bytes and at most 4104 for
  each page it changes and the root's. When the log is full, `append` does that `sync` and then a checkpoint: at most three writes for each page in
  the log (the page and two tables), 11, and one for each 1360 blocks of the log (`store::checkpoint_calls`). The size of the file is not in it. `Room::appended` and `Room::synced` say what is free after each, so the sum over many calls can be taken.
- **What the log holds and what a transaction changed** are hash tables on the page number (`table`), not one entry per page of the file. A page in the
  log's table took 4104 bytes at least in the log, so there are at most as many as the log has blocks (`Vol::lemma_held`, `TreeKv::lemma_held`). Batches that wait
  for a `sync` count: they fit in the log too. Until that `sync` they are in memory a second time, as the bytes the log will get, so at most as much again as the log is long. Opening costs what the log holds; `open_known` nothing per page of the file but for one table in memory for each 2 GB, and 2048 of the others in a cache like the next.
- **The cache** (`cache`) keeps 2048 pages read from the file, 8 MiB, the least recently used of a set of 8 going first. It is right about the *committed*
  pages (`Clean`), so a checkpoint, which moves pages from the log to the file, changes nothing in it, and a commit takes out the pages it wrote.
  `get` has `&self`, so the cache needs a cell: `vstd`'s `RwLock`, because `InvCell` is not `Sync` and `dbkv::shared` lends the database to
  threads. Reads through `shared` come one at a time, so nobody waits for it.

## A longer file

`create` allocates the whole file; its size is a limit until somebody raises it. `db_disk_file::FileDisk::grow(path, blocks)` does, on a closed file: zeros
at the end, then a sync. Nothing in the database has to know: the pages are the file's last part and those from the high-water mark on are
unused, so `open` takes the new length and allocates from it. `grow::lemma_grown`: whatever the added blocks hold, the longer device recovers to
nothing the shorter one could not. The root has the size the device had: `open` refuses a shorter one, and writes a root with the new size. `lives::theorem_lives` allows it between any two lives (`grows_to`). So a crash in the middle of `grow`
is harmless, and it can be called again.

Not taken: a sparse file (`TRUSTED.md` has "fully allocated", and a drive without space would then fail in a checkpoint, killing the database, not
refuse a commit with `Full`). Growing an open database would need `Disk` to change size, a new
premise.

## What the log says of a page

An entry is the page's number, a length, and either the page (4092 bytes) or a patch: pieces that are bytes of the page as the log has it already, or new bytes (`patch::patched`). The first entry for a page
since the log was emptied is always whole, so nothing is ever made from the page file: a crash in a checkpoint can leave a page torn there, and the log must bring it back alone. PostgreSQL does the same for the same
reason (`full_page_writes`). `redo::top` says what records leave on a page and does not mention the file; everything above it (`covers`, `redo`, recovery, checkpoint) is stated with `top` and did not change.

- `patch::diff` looks for what is where it was, and for what moved by as much as the used part of the page grew: one entry put in, taken out or changed in a node of the tree. It is proved that what it gives makes the
  new page, not that it is short; if it finds nothing shorter than a page, the entry is whole. An INSERT's patches take 30 to 60 bytes a page.
- So `Room` and `Vol::append` say *at most*: what a commit may need did not change, what it takes did.
- A batch that finds the log full is made into a record again after the checkpoint, whole, since the pages the first record spoke of are no longer in the log.
- Bytes that make no whole entry, a patch for a page the log does not have, or one that does not make 4092 bytes change nothing; no such record is ever written, and a damaged one fails its block's checksum.

**An open that checks every page** (`TreeKv::open`, `Database::open`, `Sql::open_checked`) makes at most `vol::checked_calls` writes and flushes: those of `open_known`, and for each full batch of the pages in use one log written,
flushed and emptied. That grows with the file; `open_calls` does not but for the tables. Reads are not counted: the premise has no trace of them.

**What a file was made for** (`duo::Content`) is what `create` was told: `Sql::create` says tables, `api::Database::create` keys and values, and a copy says what its source says, except that `db_guard::Db` copies always say keys and values.
`duo::made_for` reads it from a device that is not open yet, in one read and no write; its contract is that block 0 could be read so, or the device may fail. No open asks it, no other contract speaks of it and no proof rests on it: it
does not say what is in the file now, and `Sql::open` keeps its precondition. `db_cli::files::open` asks first, so `dbsh` refuses a file for keys and values; `--adopt` is the way around. An open that refused by itself would have needed a
weaker contract: now one's own sound file always opens. The byte is in block 0, since there it is read before the log is, and since a key of the map would be seen by every user of the map. It never changes, not by `adopt` either: to write
block 0 again risks the whole file.

**No user version** (SQLite's `PRAGMA user_version` and `application_id`). A number in page 0 would be transactional, but then the state of `Kv`, `VersionedStore`, `TxnDb` and the history is no longer a map, and each of
their contracts changes for it. In block 0 it would be outside the log, and a torn write of that block loses the database. As a reserved key the relation of SQL to the map would have to know it. A table of one row does
the same, in a transaction, and needs none of this; what `application_id` is for, that a file says whose it is, block 0's name does.
