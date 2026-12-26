# What the database trusts

Besides Verus, rustc and the hardware running the code. The formal statement is the contract of `Disk` in
`db/disk/src/disk.rs`; this is the same in words. Everything else is proved from it.

## The disk

1. **A flush that succeeds makes durable every byte written before it.** So the drive honours cache flushes, and the
   filesystem's `fdatasync` reaches the drive.
2. **A crash decides every byte written since the last flush on its own**: it holds the value from before, or any value
   written to it since. Writes may reach the medium in any order and be torn at any byte. Until its block is written again,
   each read of such a byte may find another of these values.
3. **A crash leaves every other byte alone.** SQLite calls 2 and 3 together "powersafe overwrite". Sector-atomic writes, which
   GoTxn and most databases assume, imply both. A drive that can lose a whole sector while rewriting it breaks 2.
4. **A read returns the block's bytes, or an error, except for damage to at most 4 consecutive bytes per 4096-byte block.**
   Nothing is assumed about how often that happens. CRC-32C provably notices all such damage (`crc::lemma_burst`), so nothing is
   assumed about checksums: it is not claimed that a torn or otherwise damaged block always fails its checksum, nor that damage
   beyond this is noticed.
5. **Only the database writes the device**, and it has a fixed size.

Not assumed: that sectors or blocks are written atomically, that writes are ordered, that a failed flush can be retried (the
device is then dead), that what is read after a crash is durable, or that it is read the same twice (recovery writes back what it
relies on).

## The adapter (`db/disk-file`, plain Rust)

That it does what the contract says with `pread`, `pwrite` and `fdatasync` on a fully allocated file. After an I/O error
Linux may keep pages in its cache that never reached the drive, and later call them clean; the file must then not be opened again
before those pages are dropped, or assumption 1 fails for them. On Linux `open` sees to that: it has the kernel drop them, and compares
each block, when it is first read, with what `O_DIRECT` reads from the drive. Elsewhere it takes a reboot.

## The argument about time

`DiskState::trace` records each state the device enters, and each operation's ensures speaks of all of them (`steps`). That
ensures holds when the operation returns, and is used for a run cut short by a crash. This is sound because every run cut short
is the beginning of one that returns: Verus proves that the code neither loops forever nor panics, but for the wait in `vstd`'s
lock (`dbkv::shared`, `dbpager::cache`), during which no device call is made, and a device call that never returns leaves the device in a state the contract also allows for one that failed.

A flush that runs beside other calls (`dbkv::shared::Flight`) is the same argument: a flush cut short is the beginning of one that ends and lands, and the `Past` that `land`
then gives has every state the device was in since it left. Nothing the others do meanwhile reaches the device.

## The process

Isolated memory, faithful loading, enough stack, and an allocator that returns disjoint memory or aborts. An abort is a crash,
which the theorem covers.

## The specifications as the claim

What a reader must check to know what was proved: `db_disk::disk` (the premise), `dbspec::bytes` (key order, scans, batches),
`dbspec::seams::{History, possible, durable, atomic}`, `dbspec::serial` and `db_txn::history` (serializability), `dbkv::db` and
`dbkv::lives` (the theorem over the device's own `trace`: between calls, inside one, and over many lives, with
`dbpager::grow::grows_to` for a file made longer between two), `dbkv::sqllives` (the same for SQL), `dbkv::kind` (a file keeps how often its commits flush), `dbkv::session` (with `session::many` and `session::told` for many threads), `script`, `text` and `rel`
(what a SQL client may rely on), and the SQL semantics in `db-query`. The traits between layers are not
trusted: each is implemented by verified code.

## Files this database did not write

Nothing is trusted: `open` has no precondition, and what it returns is a whole database or an error (`db/pager/interface.md`). It cannot tell
that a file's *contents* are what somebody once stored: a CRC is no signature, so whoever can write the file can write another
valid database into it. The same goes for a file of which `create` did not return: `open` refuses it or returns what
it happens to hold. `open_known` skips the check and requires a proof of what the device holds: that every crash image of it recovers,
which is proved of the device of a database on which `create` or `open` returned, however often it was used, crashed and opened since
(`dbkv::lives`). Plain Rust should call `open`.
`session::Sql::open` requires tables, not only keys and values (`is_rel`), which `dbkv::sqllives::theorem_sql_opens` gives for a database it wrote. For a file of anybody's, `Sql::adopt` finds it out (`engine.md`).
