# Review: `SqlFile::compact`

A fresh reader attacked it on fd87ed01, the day it was written. All of this is plain Rust; the tests are `db/guard/tests/file_compact_harder.rs`, and the order of the file calls is `db/disk-file/src/model.rs`.

| | finding | answer |
|---|---|---|
| 1 | **Acknowledged commits were lost** by a second `compact` after one whose rename had worked and whose directory flush had not: it copied the old file, which had no name any more, and forgot the new one | *Fixed*: what file it is is settled before anything else. `model.rs` had asked twice, but never compacted twice; it does now, and finds the fault if it is put back |
| 2 | **Each reopen kept the page cache in memory for good** (8 MiB at most): `vstd`'s lock does not drop what it holds. So did each growth, and each database closed, since the cache has locks | *Fixed*: `Cache::clear`, called when it is dropped. 300 compactions: 7156 kB, then 7236 |
| 3 | **The copy of a private file could be opened by others** while its zeros were written, and read later through that handle; so in `dbsh .backup`, `.compact` and `--adopt` | *Fixed*: `Draft::like` makes it for its owner alone, and gives it the original's mode before anything is in it |
| 4 | Compaction by root made the file root's | *Fixed*: the same owner and group, or an error |
| 5 | `compact_with(0)` ended everybody's transactions before it said `Size` | *Fixed* |
| 6 | A damaged page was called a failed device, a row too long for the new log too, a failed write a damaged database | *Fixed*: `Damaged` with its place, `Size`, "the device failed" |
| 7 | `Fail` said of `Io` that the transaction is rolled back, which nobody knows, and of `RolledBack` that an error did it, though a compaction can | *Fixed* |
| 8 | A file that had lost its name was refused only after all the work, and not at all if it was short | *Fixed*: it looks first, and again before the rename |
| 9 | "10 us an entry" is true of short rows | *Said* |
| 10 | Other hard links keep the old file | *Said* |

Found sound: writers, transfers, a reader, growth, `again`, `backup` and two compacting threads at once for 20 s, no increment lost or doubled; 100 kills during constant compaction; no room; a temporary name that is a directory, a link or in use; an
immutable directory; relative paths after `chdir`; the longest rows; damaged pages, which are never copied.
Not looked at: power cuts of a real drive, access lists and extended attributes (a new file has none), systems other than Linux.
