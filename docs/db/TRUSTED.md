# What the database trusts

If rustc, Verus, Z3 and vstd's specifications of std are correct, and the premises below hold, every completed call does
what its `ensures` says, and a crash at any moment loses no acknowledged commit and exposes no partial one.

## P-DISK: the block file

Stated once, as the contract of `dbspec::disk::Disk` (`db/spec/src/disk.rs`). In words, for a file of 4096-byte blocks
which only this process writes:

1. **Read back.** A successful `read` returns the block last written, whether or not it was synced.
2. **Sync.** After a successful `sync`, every block written before it survives a crash.
3. **Damage is confined to blocks in flight.** After a crash, a block not written since the last successful `sync`
   holds what was last written to it, and the file has the same length.

What is deliberately NOT assumed: that a block (or a 512-byte sector, or a byte) is written atomically, that writes
reach the disk in order, that a torn block is a mix of old and new bytes (it may hold anything), that a checksum
detects damage, or anything about a file after a call returned an error (a failed `fsync` may drop data and a later one
report success, so the first error ends the use of the file until it is opened again).

4. **Restart.** Opening the file finds the current content if only the process died (the blocks it had not synced are
   then still in flight, so a later power failure may damage them) and a crash image if the machine did.

What the premise excludes, so the theorem does not cover it: bit rot of synced data, a device that ignores the flush
command, a device whose unit of damage is larger than an aligned 4096-byte block, another process writing the file, and
opening the file again after a failed `write` or `fsync` without a reboot (Linux may then serve, as clean, data it never
wrote).

## P-ADAPTER: the forwarding

`db/os` (`dbos`), plain Rust and not verified: each `Disk` method makes the one system call its name says (`pread`,
`pwrite`, `fsync`) on a file of fixed length opened exclusively (an advisory lock), and returns `Err` when it fails.

## P-OS: the process

Memory isolation, faithful loading, sufficient stack, and an allocator that returns disjoint memory or aborts (items 1
to 3 of the server's P-OS). An abort is a crash, which the theorem covers.

## P-SPEC: the specifications as the claim

What a reader must check to know what was proved: `dbspec::disk` (the premise), `dbspec::bytes` (key order, scans,
batches), `dbspec::seams::{history, recoveries, durable, atomic}` (crash safety), the end-to-end theorem in `kvdb`, and
the SQL semantics in `dbquery`. The seam traits themselves are not trusted: each is implemented by verified code.

## How the crash statement is read

The disk's ghost `trace` holds every state the file has been in. A mutating call's `ensures` speaks of every state it
added, so it covers a crash in the middle of the call by this argument: every verified function terminates (no
`exec_allows_no_decreases_clause` in `db/`), so any interrupted run is a prefix of a completed one with the same
trace up to that point. That step is the only reasoning outside Verus.
