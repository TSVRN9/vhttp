# Benchmark against SQLite

`cargo build --release -p db-cli --features sqlite`, then `target/release/db-bench DIR [ROWS..]` (about a minute; it needs the system's libsqlite3; `ONLY=threads` for that part alone).
The numbers at the end are of phase-db-engine, 2026-12-22, with nothing else running.

**How.** Both on files in one directory, SQLite 3.45.1 with `synchronous=FULL`, both with their default cache (ours 8 MiB, SQLite's 2). Every SQL
text is parsed anew by both. An operation is repeated for 0.4 s. *Reads*, *writes* and *flushes* are calls on the file, counted by a wrapper around
`Disk` and by a VFS around SQLite's; temporary files, which SQLite never flushes, are left out. SQLite writes a log frame in two calls, header and page.

**The times are this machine's** (4 virtual CPUs at 2.3 GHz), and its drive answers a flush in 30 to 60 us, faster than most: on a consumer SSD a flush costs
0.5 to 5 ms and is all that counts in a commit. So read commits by their flushes, everything else by its time. In *Threads* the second half adds a millisecond to each flush of both.

## In short

Against SQLite in WAL mode, 20000 rows:

| | ours, times SQLite's |
|---|---|
| SELECT by key or index | 2 to 3 (6 and 8 us) |
| 100 rows by key range; join of 100 | 3.5; 5 |
| COUNT and SUM over the whole table | 18 (0.5 us a row) |
| `get`; scan of 100 entries (no SQL) | 1; 0.9 |
| one commit | 2.3 to 2.7 in time, 2 in flushes, 1.6 (INSERT) and 3.9 (UPDATE) in bytes |
| load, 1000 rows a transaction | 3.8 in time, 2 in bytes |
| opening after a crash | 12 to 80, at most 70 ms |

With threads, if a flush takes a millisecond: commits of one session 0.5 times SQLite's rate, of 4 sessions 1.8, of 8 sessions 3.9, of 32 sessions 18 times, since sessions share flushes and SQLite's do not. Four readers read as fast as
SQLite's, alone and beside writers.

## The worst costs left

1. **A commit flushes twice,** unless the database was created with one flush a commit (below). `Log::append` writes the record, flushes, sets the flag that says it follows, and flushes again, because the premise lets any byte in flight be old or new and claims nothing for checksums.
   `engine.md`, "One flush a commit", has a way without a new premise, and what it gives up. Sessions that commit together, or `run_lazy` and one `sync`, share the two.
2. **A row of a scan** costs 0.5 us: decoding it, evaluating, copying its values out. SQLite looks only at the columns asked for.
3. **Opening** costs what the log holds: it writes the log's records anew once. A smaller log opens faster. `Sql::open_checked` and `dbsh --check` read and rewrite every page in use.
4. **An UPDATE of a row deletes and inserts it**, with all its index entries also when no indexed column changed (`query/semantics.md`, "Upkeep").
5. **One writer beside readers that never pause** waits for them: a commit is alone twice, and each time waits until the reads at the store are done. With as many busy threads as processors that is the scheduler's time: 1695 commits a second
   beside 4 such readers, 6420 alone; if a flush takes a millisecond, 259 and 389.

## One flush a commit

A database made with `Flushes::One` (`dbsh --one-flush`; `pager/interface.md` says what it gives up) beside the default, 2026-12-22, 20000 rows. The machine was busy with proofs, load 4, so times are high, by the same for all;
flushes and bytes are exact. In the program's tables it is *ours, one flush*.

| operation | two flushes | one flush | SQLite, WAL |
|---|---|---|---|
| INSERT, own transaction: us, KiB, flushes | 219, 15, 2.00 | 140, 7.4, 1.00 | 90, 9.5, 1.01 |
| UPDATE by key, own transaction | 255, 23, 2.01 | 164, 14, 1.01 | 89, 5.8, 1.00 |
| DELETE by key, own transaction | 231, 15, 2.00 | 159, 9.7, 1.01 | 91, 11, 1.01 |
| commits/s, one writer | 4356 | 5761 | 8787 |
| commits/s, a flush takes 1 ms longer: 1 writer | 349 | 659 | 644 |
| 4 writers | 1045 | 1824 | 661 |
| 8 writers | 1865 | 3167 | 520 |
| 32 writers | 4048 | 5059 | 315 |
| opening an empty database: ms, writes | 6, 13 | 24, 2062 | 0.3, 0 |
| opening after 20000 rows and 200 commits | 25, 26 | 67, 2251 | 1.5, 0 |

It writes fewer bytes too: a batch of one block is one write, where the other log writes its flag again and a mirror. Opening writes the whole log, 8 MiB at the default size.

## What was

`phase-db-cursor` took away what was worst then: each row of a scan was a new search from the root, done twice, and each page looked at
was copied out whole. Now a scan takes a leaf at a time (`Kv::chunk` up to `cursor::Cursor`), a page is searched where it lies (`dbtree::page`), and a
write gives back the value it replaces, so `Mvcc` looks nothing up before it. In us each, the device calls taken out, since the drive's time changes from run to
run by more than the code's (one run a column, 20000 rows; 10 to 30% of noise):

| operation | before | cursor, long values left | search in the page | no lookup before a write | with the lead's bounds, final |
|---|---|---|---|---|---|
| load all, 1000 rows a transaction | 2861661 | 2044456 | 599406 | 638958 | 535734 |
| SELECT by primary key | 88 | 38 | 9 | 8 | 8 |
| SELECT by index | 120 | 52 | 10 | 10 | 11 |
| SELECT 100 rows by key range | 1553 | 300 | 97 | 116 | 90 |
| SELECT COUNT(*), SUM(k), whole table | 315515 | 49782 | 11792 | 18519 | 12628 |
| join, 100 rows by key | 5467 | 2403 | 432 | 450 | 404 |
| INSERT, own transaction | 261 | 211 | 124 | 135 | 150 |
| UPDATE by key, own transaction | 307 | 282 | 132 | 151 | 162 |
| DELETE by key, own transaction | 224 | 302 | 144 | 139 | 150 |
| 100 UPDATEs, one transaction | 20399 | 20610 | 9322 | 10049 | 9335 |
| get | 21 | 18 | 3 | 4 | 3 |
| scan 100 entries | 188 | 106 | 28 | 42 | 25 |
| 100 seeks in order | 2631 | 1798 | 200 | 286 | 167 |
| put and commit | 163 | 126 | 85 | 102 | 99 |
| 100 lazy commits, one sync | 9687 | 9030 | 7353 | 7417 | 6585 |

The device calls and bytes of an operation are what they were: 5.14 log writes and 24 KiB for an INSERT before, 5.14 and 24 now; loading makes the same 3 reads, 4084 log and 1978
page writes, 24248 KiB and 48 flushes to the last one. The work saved was all in the cache.
The lookup saved before a write (fourth column) does not show in these times: once a page is searched where it lies, a lookup in the cache takes 3 us of an INSERT's 130.

- *A seek past a deleted row before a leaf of 1 MB values* read all of them, 8330 blocks; it reads what it returns (`db/kvdb/tests/cost.rs` holds it below two values).
- *DROP TABLE*, one index: 1000, 2000, 4000 rows took 367, 1562, 6367 ms; now 19, 39, 107, and 8000 rows 208. `DELETE` of a range or of all rows takes the same.

Since then (`phase-db-engine`): log records hold what changed in a page, ranges are copied whole, the checksum goes by eight bytes. An INSERT wrote 24 KiB and writes 15, a load took 584 ms and takes 200, 100 lazy commits 9.3 ms and now 1.9.

## Numbers

### SQL, 2000 rows of 100 bytes with one index

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| load all, 1000 rows a transaction | ours | 1 | 13874 | 942 | 0 | 138 | 0 | 552 | 4.00 |
| load all, 1000 rows a transaction | SQLite, WAL | 1 | 3370 | 783 | 0 | 144 | 0 | 289 | 2.00 |
| load all, 1000 rows a transaction | SQLite, rollback journal | 1 | 4269 | 1409 | 4.00 | 34 | 72 | 329 | 6.00 |
| SELECT by primary key | ours | 20000 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, WAL | 20000 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, rollback journal | 20000 | 4 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| SELECT by index | ours | 20000 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, WAL | 20000 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, rollback journal | 20000 | 5 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours | 5000 | 75 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, WAL | 5000 | 22 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, rollback journal | 5000 | 24 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours | 20 | 900 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, WAL | 20 | 57 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, rollback journal | 20 | 60 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours | 1000 | 289 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, WAL | 1000 | 39 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, rollback journal | 1000 | 41 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| INSERT, own transaction | ours | 2709 | 148 | 113 | 0.00 | 3.11 | 0.14 | 13 | 2.00 |
| INSERT, own transaction | SQLite, WAL | 5000 | 78 | 68 | 0.07 | 4.31 | 0.07 | 8.94 | 1.01 |
| INSERT, own transaction | SQLite, rollback journal | 768 | 521 | 404 | 2.00 | 11 | 3.08 | 25 | 3.00 |
| UPDATE by key, own transaction | ours | 2721 | 147 | 110 | 0.00 | 3.23 | 0.18 | 14 | 2.00 |
| UPDATE by key, own transaction | SQLite, WAL | 5000 | 62 | 53 | 0.06 | 2.00 | 0.06 | 4.27 | 1.00 |
| UPDATE by key, own transaction | SQLite, rollback journal | 854 | 469 | 379 | 2.00 | 8.00 | 2.00 | 17 | 3.00 |
| DELETE by key, own transaction | ours | 1000 | 149 | 113 | 0.00 | 3.10 | 0.16 | 13 | 2.00 |
| DELETE by key, own transaction | SQLite, WAL | 1000 | 67 | 59 | 0.15 | 4.44 | 0.15 | 9.53 | 1.01 |
| DELETE by key, own transaction | SQLite, rollback journal | 868 | 461 | 373 | 2.00 | 12 | 3.19 | 26 | 3.00 |
| 100 UPDATEs, one transaction | ours | 200 | 1787 | 184 | 0 | 4.14 | 0 | 17 | 2.00 |
| 100 UPDATEs, one transaction | SQLite, WAL | 200 | 380 | 191 | 0.83 | 56 | 0.83 | 116 | 1.07 |
| 100 UPDATEs, one transaction | SQLite, rollback journal | 200 | 935 | 636 | 2.00 | 88 | 29 | 230 | 3.00 |

### SQL, 20000 rows of 100 bytes with one index

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| load all, 1000 rows a transaction | ours | 1 | 200046 | 20765 | 2.00 | 2383 | 1257 | 14560 | 48 |
| load all, 1000 rows a transaction | SQLite, WAL | 1 | 53144 | 14156 | 552 | 2397 | 552 | 7028 | 23 |
| load all, 1000 rows a transaction | SQLite, rollback journal | 1 | 58496 | 18933 | 40 | 1804 | 1198 | 7158 | 60 |
| SELECT by primary key | ours | 20000 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, WAL | 20000 | 3 | 0 | 0.14 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, rollback journal | 20000 | 4 | 0 | 1.14 | 0 | 0 | 0 | 0 |
| SELECT by index | ours | 20000 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, WAL | 20000 | 3 | 0 | 0.24 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, rollback journal | 20000 | 5 | 0 | 1.24 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours | 5000 | 77 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, WAL | 5000 | 22 | 0 | 0.53 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, rollback journal | 5000 | 24 | 1 | 1.53 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours | 20 | 9711 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, WAL | 20 | 536 | 3 | 2.65 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, rollback journal | 20 | 543 | 3 | 3.65 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours | 1000 | 331 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, WAL | 1000 | 63 | 10 | 18 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, rollback journal | 1000 | 64 | 11 | 19 | 0 | 0 | 0 | 0 |
| INSERT, own transaction | ours | 2581 | 155 | 118 | 0.00 | 3.34 | 0.37 | 15 | 2.00 |
| INSERT, own transaction | SQLite, WAL | 5000 | 68 | 58 | 0.19 | 4.36 | 0.18 | 9.49 | 1.01 |
| INSERT, own transaction | SQLite, rollback journal | 840 | 476 | 391 | 2.06 | 11 | 3.18 | 26 | 3.00 |
| UPDATE by key, own transaction | ours | 2369 | 169 | 125 | 0.01 | 4.30 | 1.38 | 23 | 2.01 |
| UPDATE by key, own transaction | SQLite, WAL | 5000 | 63 | 54 | 0.66 | 2.00 | 0.47 | 5.90 | 1.00 |
| UPDATE by key, own transaction | SQLite, rollback journal | 856 | 468 | 374 | 2.27 | 8.00 | 2.00 | 17 | 3.00 |
| DELETE by key, own transaction | ours | 1000 | 152 | 116 | 0.00 | 3.54 | 0.31 | 15 | 2.00 |
| DELETE by key, own transaction | SQLite, WAL | 1000 | 67 | 58 | 0.29 | 4.44 | 0.22 | 9.80 | 1.01 |
| DELETE by key, own transaction | SQLite, rollback journal | 867 | 462 | 375 | 2.05 | 12 | 3.19 | 26 | 3.00 |
| 100 UPDATEs, one transaction | ours | 128 | 3133 | 845 | 0.21 | 76 | 66 | 568 | 2.28 |
| 100 UPDATEs, one transaction | SQLite, WAL | 200 | 881 | 599 | 50 | 183 | 40 | 526 | 1.25 |
| 100 UPDATEs, one transaction | SQLite, rollback journal | 200 | 1907 | 1428 | 12 | 279 | 92 | 739 | 3.00 |

### Keys and values, 20000 entries of 16 + 100 bytes

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| get | ours | 20000 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| get | SQLite, WAL | 20000 | 2 | 0 | 0.30 | 0 | 0 | 0 | 0 |
| scan 100 entries | ours | 5000 | 21 | 0 | 0 | 0 | 0 | 0 | 0 |
| 100 seeks in order | ours | 2767 | 145 | 0 | 0 | 0 | 0 | 0 | 0 |
| scan 100 entries | SQLite, WAL | 5000 | 24 | 1 | 1.30 | 0 | 0 | 0 | 0 |
| put and commit | ours | 2935 | 136 | 114 | 0.00 | 3.72 | 0.89 | 18 | 2.01 |
| 100 lazy commits, one sync | ours | 50 | 1938 | 443 | 0.08 | 40 | 30 | 280 | 2.24 |
| put and commit | SQLite, WAL | 5000 | 73 | 66 | 0.95 | 2.14 | 0.65 | 6.90 | 1.00 |

### Opening after a crash, to the first answer

| engine | rows | commits since | ms | reads | writes | flushes |
|---|---|---|---|---|---|---|
| ours | 0 | 0 | 4.59 | 13 | 13 | 7 |
| SQLite, WAL | 0 | 0 | 0.16 | 6 | 0 | 0 |
| ours | 0 | 200 | 15.56 | 224 | 29 | 7 |
| SQLite, WAL | 0 | 200 | 0.43 | 218 | 0 | 0 |
| ours | 2000 | 0 | 10.24 | 110 | 109 | 7 |
| SQLite, WAL | 2000 | 0 | 0.25 | 68 | 0 | 0 |
| ours | 20000 | 0 | 69.22 | 996 | 986 | 7 |
| SQLite, WAL | 20000 | 0 | 0.84 | 623 | 0 | 0 |
| ours | 20000 | 200 | 14.27 | 190 | 26 | 7 |
| SQLite, WAL | 20000 | 200 | 1.20 | 835 | 0 | 0 |

### Threads, 20000 rows

Every write is an UPDATE by key in a transaction of its own, every read a SELECT by key on a snapshot of its own.

| a flush takes longer by | writers | readers | engine | commits/s | reads/s | flushes a commit |
|---|---|---|---|---|---|---|
| 0 us | 1 | 0 | ours | 6420 |  | 2.00 |
| 0 us | 1 | 0 | SQLite, WAL | 15247 |  | 1.00 |
| 0 us | 2 | 0 | ours | 8706 |  | 1.00 |
| 0 us | 2 | 0 | SQLite, WAL | 15303 |  | 1.00 |
| 0 us | 4 | 0 | ours | 10587 |  | 0.50 |
| 0 us | 4 | 0 | SQLite, WAL | 14935 |  | 1.00 |
| 0 us | 8 | 0 | ours | 11188 |  | 0.29 |
| 0 us | 8 | 0 | SQLite, WAL | 14238 |  | 1.00 |
| 0 us | 32 | 0 | ours | 7392 |  | 0.07 |
| 0 us | 32 | 0 | SQLite, WAL | 9720 |  | 1.00 |
| 0 us | 0 | 1 | ours |  | 179976 |  |
| 0 us | 0 | 1 | SQLite, WAL |  | 294163 |  |
| 0 us | 0 | 4 | ours |  | 488936 |  |
| 0 us | 0 | 4 | SQLite, WAL |  | 461804 |  |
| 0 us | 1 | 1 | ours | 5556 | 110478 | 2.00 |
| 0 us | 1 | 1 | SQLite, WAL | 13007 | 189059 | 1.00 |
| 0 us | 1 | 4 | ours | 1695 | 265668 | 2.00 |
| 0 us | 1 | 4 | SQLite, WAL | 6758 | 278722 | 1.01 |
| 0 us | 4 | 4 | ours | 1443 | 275212 | 0.52 |
| 0 us | 4 | 4 | SQLite, WAL | 6353 | 260181 | 1.00 |
| 1000 us | 1 | 0 | ours | 389 |  | 2.01 |
| 1000 us | 1 | 0 | SQLite, WAL | 779 |  | 1.00 |
| 1000 us | 2 | 0 | ours | 723 |  | 1.04 |
| 1000 us | 2 | 0 | SQLite, WAL | 792 |  | 1.00 |
| 1000 us | 4 | 0 | ours | 1354 |  | 0.52 |
| 1000 us | 4 | 0 | SQLite, WAL | 766 |  | 1.00 |
| 1000 us | 8 | 0 | ours | 2206 |  | 0.28 |
| 1000 us | 8 | 0 | SQLite, WAL | 562 |  | 1.00 |
| 1000 us | 32 | 0 | ours | 4409 |  | 0.07 |
| 1000 us | 32 | 0 | SQLite, WAL | 240 |  | 1.28 |
| 1000 us | 1 | 1 | ours | 406 | 175054 | 2.01 |
| 1000 us | 1 | 1 | SQLite, WAL | 782 | 284450 | 1.00 |
| 1000 us | 1 | 4 | ours | 259 | 339608 | 2.00 |
| 1000 us | 1 | 4 | SQLite, WAL | 765 | 329596 | 1.00 |
| 1000 us | 4 | 4 | ours | 756 | 317922 | 0.51 |
| 1000 us | 4 | 4 | SQLite, WAL | 691 | 325309 | 1.00 |
