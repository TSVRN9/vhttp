# Benchmark against SQLite

`cargo build --release -p db-cli --features sqlite`, then `target/release/db-bench DIR [ROWS..]` (about half a minute a size; it needs the
system's libsqlite3). Measured on phase-db-onefile's code (one file, page cache, group commit), 2026-12-22.

**How.** Both on files in one directory, SQLite 3.45.1 with `synchronous=FULL`, both with their default cache (ours 8 MiB, SQLite's 2). Every SQL
text is parsed anew by both. An operation is repeated for 0.4 s. *Reads*, *writes* and *flushes* are calls on the file, counted by a wrapper around
`Disk` and by a VFS around SQLite's; temporary files, which SQLite never flushes, are left out. SQLite writes a log frame in two calls, header and page.

**The times are this machine's** (4 virtual CPUs at 2.3 GHz), and its drive answers a flush in 30 to 60 us, faster than most: on a consumer SSD a flush costs
0.5 to 5 ms and is all that counts in a commit. So read commits by their flushes, everything else by its time.

## The three worst costs

**1. Each row of a scan is a new search from the root, done twice** (700 times SQLite's time on a whole table: 23 us a row, no device call).
`db_query::store::next_row` (`store.rs:849`) and `ixscan.rs:151` get a row by one `seek` from just after the last key: the map has no cursor. `Mvcc::seek`
(`txn/src/mvcc.rs:481`) asks the tree for the entry and then, line 512, `get`s the same key again, for its value at the version wanted, also when there is no
undo record and the first answer is already right. By count, in 2000 rows: 2 descents and 6 decoded pages a row. A SELECT by primary key makes
5 descents: 3 `get`s (one is the schema) and 2 `seek`s, the second of which looks for a row after the only one there can be.
*First step, tried without proofs:* return the first answer when `i0 == undo.len()`. Whole table 467 to 249 ms, 100 rows 2.4 to 1.3 ms, by key 71 to 49 us.
*Then:* a cursor in `Kv` and `OrderedMap`, or `scan` in bounded batches. `Kv::scan` gives 100 entries in 109 us; as 100 seeks they take 2900.

**2. To look at one entry of a page, all are copied out** (61% of the instructions of a scan; 20 us a `get` with nothing read from the device, SQLite 2).
`dbtree::node::decode` (`node.rs:788`) gives every key and value of a page a vector of its own (`slice`, 824 and 825), about 80 allocations for each of
the pages on the way down; allocation is the largest single entry in the profile. `descend` (`btree.rs:371`) then uses one of them. The writes do it too: an
INSERT with one index decodes 18 pages, 42% of its instructions, because `Mvcc::before` (`mvcc.rs:306`) looks up each old value from the root, whether a
snapshot needs it or not, before the tree finds the same leaf again. It is the reason loading takes 30 times as long.
*Fix:* search in the page's bytes (`find` on the encoded page, proved equal to `find` on `decode` of it), and copy only what is returned.

**3. A commit flushes twice and writes whole pages** (2 flushes and 24 KiB for one row; SQLite 1 and 9). `Log::append` writes the
record's blocks, flushes (`log.rs:1279`), then rewrites the last block of the record before with the flag that says another follows, and flushes again (1323), because the premise lets any byte in flight be old or
new and claims nothing for checksums. So on a drive where flushes count, a commit takes twice SQLite's time whatever else is done. The record holds each
changed page in full (4100 bytes, `vol.rs:1095`), in blocks no other commit shares. *Fix:* not in the code alone. One flush needs a premise that a
torn record fails its checksum, which SQLite and PostgreSQL take and `TRUSTED.md` refuses: the owner's decision. Without it, `commit_lazy` and one `sync` divide the
cost: 100 commits took 2.7 flushes.

Next after these:

- **Opening reads and rewrites every page in use** (81 ms for 20000 rows, SQLite 0.8; it grows with the data). `Sql::open` (`session.rs:977`) calls `db::open`, which checks
  any file, though its own precondition is what `open_known` asks for. With `open_known` it took 18 ms, most of it the log. One word to change, if
  the check is not wanted there.
- **An UPDATE of a row deletes and inserts it**, with all its index entries also when no indexed column changed (`query/semantics.md`, "Upkeep").
- **Checkpoints happen inside a commit** and write every page of the log: the page writes above are these, spread over the commits.

What is good: pages read from the device are no longer a cost once the cache is warm. On phase-db-lead at 0f66b573, without it, a SELECT by key made 7 reads and took
141 us, the whole table 1130 ms; the three costs above were the same three.

## Numbers

### SQL, 20000 rows of 100 bytes with one index

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| load all, 1000 rows a transaction | ours | 1 | 1702374 | 37857 | 3.00 | 4084 | 1978 | 24248 | 48 |
| load all, 1000 rows a transaction | SQLite, WAL | 1 | 54372 | 16041 | 552 | 2397 | 552 | 7028 | 23 |
| load all, 1000 rows a transaction | SQLite, rollback journal | 1 | 58880 | 19627 | 40 | 1804 | 1198 | 7158 | 60 |
| SELECT by primary key | ours | 5605 | 71 | 0 | 0.23 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, WAL | 20000 | 3 | 0 | 0.14 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, rollback journal | 20000 | 4 | 0 | 1.14 | 0 | 0 | 0 | 0 |
| SELECT by index | ours | 3662 | 109 | 0 | 0.00 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, WAL | 20000 | 4 | 0 | 0.24 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, rollback journal | 20000 | 5 | 0 | 1.24 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours | 165 | 2436 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, WAL | 5000 | 23 | 0 | 0.55 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, rollback journal | 5000 | 23 | 1 | 1.55 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours | 1 | 466882 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, WAL | 20 | 660 | 3 | 2.65 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, rollback journal | 20 | 510 | 3 | 3.65 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours | 54 | 7519 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, WAL | 1000 | 64 | 10 | 18 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, rollback journal | 1000 | 71 | 11 | 19 | 0 | 0 | 0 | 0 |
| INSERT, own transaction | ours | 1189 | 337 | 142 | 0.57 | 5.14 | 0.89 | 24 | 2.01 |
| INSERT, own transaction | SQLite, WAL | 5000 | 65 | 55 | 0.17 | 4.33 | 0.16 | 9.37 | 1.01 |
| INSERT, own transaction | SQLite, rollback journal | 1007 | 397 | 318 | 2.05 | 12 | 3.21 | 26 | 3.00 |
| UPDATE by key, own transaction | ours | 985 | 409 | 171 | 0.87 | 5.00 | 1.57 | 26 | 2.01 |
| UPDATE by key, own transaction | SQLite, WAL | 5000 | 60 | 51 | 0.58 | 2.00 | 0.39 | 5.58 | 1.00 |
| UPDATE by key, own transaction | SQLite, rollback journal | 1035 | 387 | 308 | 2.28 | 8.00 | 2.00 | 17 | 3.00 |
| DELETE by key, own transaction | ours | 787 | 508 | 205 | 0.91 | 5.13 | 0.89 | 24 | 2.01 |
| DELETE by key, own transaction | SQLite, WAL | 1000 | 66 | 57 | 0.71 | 4.43 | 0.64 | 11 | 1.01 |
| DELETE by key, own transaction | SQLite, rollback journal | 929 | 431 | 342 | 2.07 | 12 | 3.19 | 26 | 3.00 |
| 100 UPDATEs, one transaction | ours | 19 | 21130 | 2008 | 88 | 183 | 96 | 1117 | 2.32 |
| 100 UPDATEs, one transaction | SQLite, WAL | 200 | 847 | 568 | 50 | 183 | 40 | 527 | 1.25 |
| 100 UPDATEs, one transaction | SQLite, rollback journal | 177 | 2260 | 1639 | 12 | 279 | 92 | 741 | 3.00 |

### Keys and values, 20000 entries of 16 + 100 bytes

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| get | ours | 19616 | 20 | 0 | 0.00 | 0 | 0 | 0 | 0 |
| get | SQLite, WAL | 20000 | 2 | 0 | 0.30 | 0 | 0 | 0 | 0 |
| scan 100 entries | ours | 3482 | 115 | 0 | 0 | 0 | 0 | 0 | 0 |
| 100 seeks in order | ours | 132 | 3039 | 0 | 0 | 0 | 0 | 0 | 0 |
| scan 100 entries | SQLite, WAL | 5000 | 24 | 1 | 1.30 | 0 | 0 | 0 | 0 |
| put and commit | ours | 1870 | 214 | 116 | 0.78 | 4.00 | 1.22 | 21 | 2.01 |
| 100 lazy commits, one sync | ours | 44 | 9366 | 1713 | 77 | 203 | 79 | 1131 | 2.82 |
| put and commit | SQLite, WAL | 5000 | 67 | 60 | 0.98 | 2.16 | 0.66 | 6.98 | 1.00 |

### Opening after a crash, to the first answer

| engine | rows | commits since | ms | reads | writes | flushes |
|---|---|---|---|---|---|---|
| ours | 0 | 0 | 3.29 | 10 | 10 | 4 |
| SQLite, WAL | 0 | 0 | 0.15 | 6 | 0 | 0 |
| ours | 0 | 200 | 22.51 | 634 | 634 | 4 |
| SQLite, WAL | 0 | 200 | 0.43 | 218 | 0 | 0 |
| ours | 2000 | 0 | 10.41 | 150 | 150 | 4 |
| SQLite, WAL | 2000 | 0 | 0.23 | 68 | 0 | 0 |
| ours | 20000 | 0 | 81.24 | 1787 | 1796 | 8 |
| SQLite, WAL | 20000 | 0 | 0.79 | 623 | 0 | 0 |
| ours | 20000 | 200 | 94.74 | 2421 | 2438 | 12 |
| SQLite, WAL | 20000 | 200 | 1.14 | 835 | 0 | 0 |
