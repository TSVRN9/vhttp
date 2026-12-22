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

- The log writes back each block recovery relied on, then flushes. So does `duo` with the header.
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
pages are written and flushed inside one checkpoint, before `reset`), so each flush carries the same bytes as with two files, and there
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
assumption in it: an owner decision, not made here.

The flag is three copies at offsets 4084, 4088 and 4092, read by majority. Torn, it may be read either way, and both are right:
the batch was not acknowledged. Damage to a read reaches one copy at most. Recovery writes back every block it accepts with
whole flags and flushes, so its answer is final; that makes recovery cost one write of the log.

Emptying the log is the same write in reverse on block 0. The log does not wrap around, as in SQLite: reset it at a checkpoint.

## What checksums are for

Damage on reads. `crc::lemma_burst`: two sealed strings that differ within 4 consecutive bytes are equal, so all damage the
contract of `read` allows is noticed. A torn page is not claimed to fail its checksum; the page store says an unsettled page
is lost, and whoever writes pages in place needs the log to give them back.

They also cover the block's own number (`crc::stamp`), which is not stored, so no format pays for it. A block written to the wrong place, or
read from it, fails its checksum there. That is certain while both numbers are below 2^32 (`crc::lemma_place`): the two checksummed strings differ
in 4 consecutive bytes, those of the number. This says nothing of a block that is in its place and old (`open-questions.md`, 4).

## Old blocks and lost writes

**Being built; this section is the design, and says so until the proofs pass.** A drive that loses a write it acknowledged leaves the block's old contents, with a right checksum for the
right place. To refuse them a reader must know from elsewhere which version to expect. Nothing here is a premise: the crash theorems do not use it, and what
is said of old blocks is said of any image that has one.

### What says which version

- **A version goes under the checksum with the block's number** (`crc::tag`), and takes no room, as the number does not. Version and number are 4 bytes each, so
  one wrong version differs in 4 consecutive bytes and is refused for certain. Versions are 31 bits and wrap, so an old block passes only
  if its age is a multiple of 2^31 - 1 generations. No checksum of 32 bits can do better.
- **A tree of versions.** A table block has 1020 entries of 4 bytes, the versions of the pages, or of the table blocks, below it. Two levels of table blocks lie among
  the pages, four blocks before each 1020 pages, so a file can still be made longer. The top level, 1000 entries, is in the log. That covers 1000 * 1020 * 1020 pages, 4 TB;
  a file has no more pages than that. An entry 0 says "never written", and then nothing is read.
- **A table block has two places**, and the entry above it says which one counts. A checkpoint writes the other one, so table blocks need not be logged.
- **The root commits with the emptying of the log.** There are two logs, used in turn. The first record of each is the root: its generation, the device's size, the top entries. A checkpoint
  writes the pages and the changed table blocks, then the new root as the first record of the other, empty log. That one append is the commit: until its flag is
  durable the old log and the old tables count, from then on the new ones. Then the old log is emptied. If both logs hold something the later generation counts.

### The log

- **A block of the log has the generation under its checksum** too, so one left from an earlier use of the log is refused. The first block, which says what the
  generation is, cannot have it. If that one is old, so are the entries in it, and every page changed since is refused by its version.
- **Each commit's flag has a mirror**, three bytes in a block beside the log, written with the flag before the same flush. The log goes on if either says so. If one write is
  lost the other is there, so the log is not read as ending early: the commit is found, which is better than refusing it. A crash that leaves one of the two leaves a commit that was under way, and both answers are right.

### At `open`

- The log found is copied into the other one under a generation two higher. So no version is used twice for different contents, although a crash can leave blocks of a
  checkpoint that did not finish.
- **The device's size** is in the root. A device shorter than that is refused. A longer one is taken as it is, and the next root says so: `grow` needs no write of its
  own that could be torn.

### Costs

- A checkpoint of `k` pages reads and writes at most `2 k` table blocks, whatever the size of the file: at most `k` on each of the two levels.
- A `sync` writes one block more than before, the mirror. It cannot be had for nothing: if the last flush of a commit covers a single write and that is lost, the device is exactly
  as if the power had failed before it, and such a device must open. No flush is added to a `sync`. A checkpoint has one more.
- The file has two logs of the size asked for, each with one block for the root and one for each 1360 blocks for the mirrors, and 0.4 % for the tables.
- A page read from the file needs its table blocks. They are kept in a cache of their own.

### What is not covered

A page, both its table blocks and the root that are *all* old and fit together: then the device as a whole is one it once was. Only something outside it could tell.

### Alternatives not taken

- *Logging the table blocks* (the ordinary way to write a page): each commit's largest size would shrink, since the log must keep room for them, and the log would still not know its generation.
- *Versions in the B-tree's own pointers* (Btrfs): every commit would then change every page up to the root.
- *Reading back after the flush, before the log is emptied*: finds a write lost at once, not a block that turns old later.
- *A page of flags or a counter for the length of the log*: a counter is torn by a crash, and a torn block may have a right checksum by chance; single bytes are not torn.

## Failures

After a failed write or flush the device is dead and every later call fails, since what a repeated flush means is unknown (the
2018 PostgreSQL fsync finding). `Err` never claims that a batch is absent: after a reopen it may be there or not.

## Formats

- Page: 4092 bytes, CRC-32C (little endian) of the page's number (8 bytes, not stored) and the page.
- Log block: payload length (4), payload (up to 4076) and zeros, CRC-32C (4) of the block's number in the log and all this, flag (12: all 1 or all 0). Block 0's payload is
  `vdblog02`.
- Record: length (4), bytes. A batch starts on a fresh block; a record may cross blocks inside its batch.

## Sizes and costs

A batch takes `ceil(bytes / 4076)` blocks, rewrites one more, and flushes twice. Recovery holds the log in memory three times (its
pages, their bytes in one string, the records), and writes all of it back and flushes, after a clean shutdown too: `reset`
before closing makes the next open cheap.
