# db-disk: design and why

What is assumed: `docs/db/TRUSTED.md`. What is offered: `interface.md`. This file: the choices.

## The crash model

`Media.may` holds, for each byte, the set of values a crash can leave there. A write adds to the sets of the bytes it covers, a
flush cuts every set down to the current value. That covers reordering, tearing at any byte, and writes the OS sends out
early. GoTxn and VeriBetrKV assume atomic sectors or blocks; that is one more thing to trust, and it was not needed.

A crash of the process alone loses nothing the OS holds, but what is then read is not durable yet. `Media::crashes_to`
allows for this.

**What was in flight at a crash is not settled by reading it, nor by a flush.** `Media::loose` marks the blocks not written since a crash. A
read of one finds any mix of what each byte may be (`shows`), the next read another; only a write ends it. A half-programmed flash
page behaves so. The consequences:

- `open` writes the log that was found into the other half and flushes, before anything else relies on it. `duo` writes the header back.
- A crash image of the log can mix what several earlier crashes left, so recovery is not stated as "the image refines one image" but by
  outcomes: whatever is recovered now, a crash image of the first state would have given too (`wal_could`, `log::could`).
- A page in flight is always still in the log. It is never read from the page file before the checkpoint has written it again, so no
  rewrite at open is needed for it: `PagesView::pages` has nothing for such a page, `gives` says what a read may find, and
  `vol::covers` that the log has every page that is in no state to be read. `open_known` therefore costs what it did.
- Pages never used by the committed state can be loose with nothing in the log about them. Recovery's outcomes are compared up
  to the high-water mark (`redo::trim`); above it nothing is ever read.

### A weaker premise is known to be enough

Assumption 2 of `TRUSTED.md` (each byte in flight is old or new) can be dropped for "a 4096-byte block in flight may hold anything",
which also covers a drive that loses a sector while rewriting it. Commit `ea9bf185`, `crates/db-disk`, is this log proved so, with
atomic page batches and checksum pages on top. What it needs: the commit flag alone in its own block, so that writing it puts no
data in flight. That costs one more block per batch, still two flushes. That commit assumes exact reads instead of assumption
4, so the two premises are not ordered as they stand. Taking the weaker crash rule here means changing `disk::Media`, the log
format and `dbpager`, which rests on this premise.

## One file

The log and the pages are parts of one device. The device is not split into two objects that each satisfy `Disk`: whoever holds one of
them could then say nothing of the other, and a flush, which reaches both, would have to be hidden from one. Instead the device is an
argument (GoTxn's shared `disk.Disk` does the same) and `Part::steps` says what became of the blocks outside. So `Disk`, the premise, is as it
was, and the crash states of the database are the entries of the device's own `trace`.

A flush for one part settles the other too. That costs nothing: the log's flushes come in `sync` and `reset`, when no page is in flight (the
pages are written and flushed inside one checkpoint, before the log is emptied), so each flush carries the same bytes as with two files, and there
are as many: two a commit, two more a checkpoint. It gains a little at open, where one flush does for both.

The log comes first and the pages last, so that the file can be made longer: the header names the log's length, not the file's.

## Crash safety in the ensures

The device records every state it enters (`trace`), and each operation's ensures says what recovery yields from every new one
(`steps`). The alternative is PoWER (Verus's verified-storage): a permission each write must satisfy. It needs no argument that
operations return, but adds a permission type to every signature and to the trust in who may make one. Verus proves
termination, so the trace costs less. The argument is in `TRUSTED.md`.

## The log has no checksum in its commit rule

The usual log (RocksDB, SQLite) writes a batch with a checksum and flushes once; recovery stops at the first bad checksum. A torn
batch whose checksum matches by chance is then recovered as if it were whole, so exact recovery rests on an assumption
about checksums. Here a batch is written past the end of the log and flushed, then the flag of the last block is set and
flushed. **No assumption about checksums is needed; the price is two flushes per batch instead of one.** Group commit
(`append` many, `sync` once) spreads that over the batch. Offering the one-flush format too would mean a theorem with an
assumption in it: an owner decision, not made here. `db_disk::ring` needs one flush without any such assumption, but does not notice a lost last write (`engine.md`).

The flag is three copies at offsets 4084, 4088 and 4092, read by majority. Torn, it may be read either way, and both are right:
the batch was not acknowledged. Damage to a read reaches one copy at most. The mirror (below, "Old blocks and lost writes") is three copies too.

Emptying a log is the same write in reverse on block 0. A log does not wrap around, as in SQLite: a checkpoint goes over to the other one.

## What checksums are for

Damage on reads. `crc::lemma_burst`: two sealed strings that differ within 4 consecutive bytes are equal, so all damage the
contract of `read` allows is noticed. A torn page is not claimed to fail its checksum; the page store says an unsettled page
is lost, and whoever writes pages in place needs the log to give them back.

They also cover the block's own number (`crc::stamp`), which is not stored, so no format pays for it. A block written to the wrong place, or
read from it, fails its checksum there. That is certain while both numbers are below 2^32 (`crc::lemma_place`): the two checksummed strings differ
in 4 consecutive bytes, those of the number. A block that is in its place and old is the next section's.

## Old blocks and lost writes

A drive that loses a write it acknowledged leaves the block's old contents, with a right checksum for the right place. To refuse them a reader must know from
elsewhere which version to expect. Nothing here is a premise: the crash theorems do not use it, and what is said of old blocks is said of any image that has one
(`dbpager::place`).

### What says which version

- **A page's version is in the page**, in its last 4 bytes, under the checksum with the block's number. The 4 bytes it takes from the page are in the page's
  table, so whoever uses pages still has 4092 bytes. Not hidden in the checksum, as the number is: then the proof that a block from another place is refused
  would hold only for the same version.
- **A tree of versions** (`dbpager::tree`). A table has the versions and the last bytes of 508 pages; a table above it the versions of 1020 tables; the root, the first
  record of the log, those of 1020 such. So a file has at most 528,523,200 pages, 2 TB. Version 0 says "never written", and then nothing is read.
- **The file is cut into groups of 512 blocks**: two for the group's table, two for a table of tables (which only every 1020th group uses), 508 pages. So a file can still be
  made longer. The tables take 0.8 %.
- **A table has two blocks**, and the version above it says which one counts. A checkpoint writes the other one, so tables are not logged.
- **The root commits with the emptying of the log.** There are two logs, used in turn. The first record of each is the root: its generation, the device's size, the top table. A
  checkpoint writes the pages and the changed tables, flushes, and then writes the new root as the first record of the other, empty log. That one record is the commit:
  until its flag is durable the old log and the old tables count, from then on the new ones. Then the old log is emptied. If both hold something the later generation counts.

### The log

- **A block of the log has its generation under its checksum**, so one left from an earlier use of the log is refused (`log::lemma_aged`). The first one, which says what the
  generation is, cannot have it. If that one is old, so are the versions in it, and page 0, which every commit changes, is refused by its version.
- **Each batch's flag has a mirror**, three bytes in a block behind the log, written with the flag before the same flush. The log goes on if either says so. If the last flag's write is
  lost, the mirror is there, and the log does not end early: the commit is *found*, which is better than an error (`Log::lemma_lost` up to `Vol::lemma_lost`). A crash that leaves one of the two
  leaves a commit that was under way, and both answers are right.

### At `open`

The log that was found is written into the other half, one generation on: from then on what is there is known, whatever was in flight at the crash. The generation it takes is
the one a checkpoint that the crash cut off would have used, so no version is given to two different contents.

Of a file that is known to be a database (`Store::open`, `known`) and as long as it was, the tables then stay where they are: they were flushed when the header was read
(`reopen::lemma_still_rests`, `Store::resume`). Otherwise every table is read and written into its other block, and a second turn has a root that names those, and the size the device has now.
A crash anywhere in it finds what it would have found before (`dbpager::reopen`).

A known file's tables are thus not looked at when it opens. So each is compared with its version when it is read (`Tree::low`), as each page is. Without that an old table
vouches for the old pages it names; `db-stress --lies` found it (seed 30232).

**The device's size** is in the root. A device shorter than that is refused. A longer one is taken as it is and the next root says so, which commits as every root does: `grow` needs no write of its
own that could be torn.

### Costs

- **A checkpoint of `k` pages makes at most `3 k + 11 + (l + 5) / 1360` writes and flushes** (`store::checkpoint_calls`, in the `ensures` of `Store::checkpoint` and, with the log's length for `k`, of every call above it that can
  cause one): each page, at most one table for it and one table above that, and what the two logs take, `l` being the log's blocks. The file's size is not in it. It reads at most one table for each page, all of them
  before it writes anything, so that a read that fails is an error that changes nothing (`Store::gather`); the tables of tables are in memory. (Reads leave no trace in the model, so this bound is the code's, not an `ensures`.)
- A `sync` writes one block more than before, the mirror. It cannot be had for nothing: if the last flush of a commit covers a single write and that is lost, the device is exactly
  as if the power had failed before it, and such a device must open. No flush is added to a `sync`.
- The file has two logs of the size asked for, each with four blocks more and one for each 1360 for the mirrors.
- An open of a known file makes at most `29 + 2 (l + (l + 5) / 1360)` writes and flushes and one for each table (`store::open_calls`, in the `ensures` up to `dbkv::db::open_known`,
  `Database::open_own` and `Sql::open`; `gave_up` for one that fails). The bound allows for a device that grew. If it did not, the log is written once and no table; that is the code's, not an `ensures`.
- In memory: the tables of tables, one page for 2 GB of file, and 2048 tables in a cache of their own, 8 MiB.

### What is not covered

- Pages, tables and root that are *all* old and fit together: then the device as a whole is one it once was. Only something outside it could tell.
- A block that is exactly 2^31 - 1 generations old.
- An old block of the log that is also in the wrong place: each is refused by proof, both at once only by the checksum's odds.

### Alternatives not taken

- *The checked open writing each page back in place, not through the log*: the bytes are the same, so by the premises no crash image is new and it would be enough. But then a sector that a power cut
  destroys is the only copy of its page, and that open is for a file somebody doubts; through the log there are two. Since `open_known` no open that has to be quick does this.
- *One table block for each 1000 pages of the file, all written at each checkpoint*: no second level, but the cost grows with the file.
- *Logging the tables* (the ordinary way to write a page): each commit's largest size would shrink, since the log must keep room for them.
- *Versions in the B-tree's own pointers* (Btrfs): every commit would then change every page up to the root.
- *Pages of 4088 bytes*: simpler, but the tree's format and its limits would change for it.
- *Reading back after the flush, before the log is emptied*: finds a write lost at once, not a block that turns old later.
- *A counter for the length of the log*: a counter is torn by a crash, and a torn block may have a right checksum by chance; single bytes are not torn.

## Failures

After a failed write or flush the device is dead and every later call fails, since what a repeated flush means is unknown (the
2018 PostgreSQL fsync finding). `Err` never claims that a batch is absent: after a reopen it may be there or not.

## Formats

- Block of the page file: 4092 bytes, CRC-32C (little endian) of the block's number (8 bytes, not stored) and those. The last 4 of the 4092 are the version.
- Table: 508 versions, 508 last words of pages, or 1020 versions of tables; 4 bytes each, little endian. Then two or six bytes of nothing, and its own version.
- Log block: payload length (4), payload (up to 4076) and zeros, CRC-32C (4) of the block's number in its log (from block 2 on with the generation), not stored, and all this, flag (12: all 1 or all 0). Block 0's payload is
  `vdblog04`.
- Record: length (4), bytes. A batch starts on a fresh block; a record may cross blocks inside its batch.

## Sizes and costs

A batch takes `ceil(bytes / 4076)` blocks, rewrites one more and a mirror, and flushes twice. Recovery holds the log in memory three times (its
pages, their bytes in one string, the records), and writes all of it twice, after a clean shutdown too. So a log is at most 1,000,000 blocks.
