# What the database trusts

Besides Verus, rustc and the hardware running the code. The formal statement is the contract of `Disk` in
`crates/db-disk/src/disk.rs`; this is the same in words. Everything else is proved from it.

## The disk

1. **A flush that succeeds makes durable every byte written before it.** So the drive honours cache flushes, and the
   filesystem's `fdatasync` reaches the drive.
2. **A crash decides every byte written since the last flush on its own**: it holds the value from before, or any value
   written to it since. Writes may reach the medium in any order and be torn at any byte.
3. **A crash leaves every other byte alone.** SQLite calls 2 and 3 together "powersafe overwrite". Sector-atomic writes, which
   GoTxn and most databases assume, imply both. A drive that can lose a whole sector while rewriting it breaks 2.
4. **A read returns the block's bytes, or an error, except for damage to at most 4 consecutive bytes per 4096-byte block.**
   Nothing is assumed about how often that happens. CRC-32C provably notices all such damage (`crc::lemma_burst`), so nothing is
   assumed about checksums: it is not claimed that a torn or otherwise damaged block always fails its checksum.
5. **Only the database writes the device**, and it has a fixed size.

Not assumed: that sectors or blocks are written atomically, that writes are ordered, that a failed flush can be retried (the
device is then dead), or that what is read after a crash is durable (recovery flushes before it reads).

## The adapter (`crates/db-disk-file`, plain Rust)

That it does what the contract says with `pread`, `pwrite` and `fdatasync` on a fully allocated file. After an I/O error
Linux may keep pages in its cache that never reached the drive, and later call them clean; the file must then not be opened again
before those pages are dropped (a reboot, or `POSIX_FADV_DONTNEED`), or assumption 1 fails for them.

## The argument about time

`DiskState::trace` records each state the device enters, and each operation's ensures speaks of all of them (`steps`). That
ensures holds when the operation returns, and is used for a run cut short by a crash. This is sound because every run cut short
is the beginning of one that returns: Verus proves that the code neither loops forever nor panics, and a device call that never
returns leaves the device in a state the contract also allows for one that failed.
