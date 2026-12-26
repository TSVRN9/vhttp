# Benchmark against SQLite

`cargo build --release -p db-cli --features sqlite`, then `target/release/db-bench DIR [ROWS..]` (about a minute; it needs the system's libsqlite3; `ONLY=threads` for that part alone).
The numbers at the end are of phase-db-engine at 22950556, 2026-12-22, one run, with nothing else running.

**How.** Both on files in one directory, SQLite 3.45.1 with `synchronous=FULL`, both with their default cache (ours 8 MiB, SQLite's 2). Every SQL
text is parsed anew by both. An operation is repeated for 0.4 s. *Reads*, *writes* and *flushes* are calls on the file, counted by a wrapper around
`Disk` and by a VFS around SQLite's; temporary files, which SQLite never flushes, are left out. SQLite writes a log frame in two calls, header and page.

**The times are this machine's** (4 virtual CPUs at 2.3 GHz), and its drive answers a flush in 30 to 60 us, faster than most: on a consumer SSD a flush costs
0.5 to 5 ms and is all that counts in a commit. So read commits by their flushes, everything else by its time. In *Threads* the second half adds a millisecond to each flush of both.

## In short

Against SQLite in WAL mode, 20000 rows:

| | ours, times SQLite's |
|---|---|
| SELECT by key or index | 1.5 to 2 (5 and 6 us) |
| 100 rows by key range; join of 100 | 1.8; 3.3 |
| COUNT and SUM over the whole table | 12 (0.3 us a row) |
| `get`; scan of 100 entries (no SQL) | 1.5; 0.8 |
| one commit | 2 to 3.6 in time, 2 in flushes, 1.6 (INSERT) and 3.7 (UPDATE) in bytes |
| one commit, database of one flush | 1.5 to 1.9 in time, 1 in flushes, 0.8 and 2.4 in bytes |
| load, 1000 rows a transaction | 3.9 in time, 2 in bytes |
| opening after a crash | 12 to 84, at most 89 ms |

With threads, if a flush takes a millisecond: commits of one session 0.5 times SQLite's rate (one flush: 1.0), of 4 sessions 1.8 (3.3), of 8 sessions 4.5 (7), of 32 sessions 15 times (19), since sessions share flushes and SQLite's do not. Four readers read 1.3 times as fast as
SQLite's alone, and between 0.6 and 1.4 times beside writers.

## The worst costs left

1. **A commit flushes twice,** unless the database was created with one flush a commit (below). `Log::append` writes the record, flushes, sets the flag that says it follows, and flushes again, because the premise lets any byte in flight be old or new and claims nothing for checksums.
   `engine.md`, "One flush a commit", has a way without a new premise, and what it gives up. Sessions that commit together, or `run_lazy` and one `sync`, share the two.
2. **A row of a scan** costs 0.3 us, about 4300 instructions in many small parts, a quarter of them allocation: decoding it, evaluating, copying its values out. SQLite looks only at the columns asked for.
3. **Opening** costs what the log holds: it writes the log's records anew once. A smaller log opens faster. `Sql::open_checked` and `dbsh --check` read and rewrite every page in use.
4. **An UPDATE that changes the key or a UNIQUE column** takes the row out and puts it in again, with its entries in all indexes. Any other writes
   the row and the changed entries in place, since 2026-12-23; the tables below are from before that. In KiB at 20000 rows (measured beside other
   work, so no times): one UPDATE by key 22 to 19 (one flush 15 to 10; SQLite, WAL, 5.9), 100 in one transaction 550 to 208 (one flush 785 to
   339; SQLite, WAL, 534).
5. **One writer beside readers that never pause** waits for them: a commit is alone twice, and each time waits until the reads at the store are done. With as many busy threads as processors that is the scheduler's time: 3042 commits a second
   beside 4 such readers, 5258 alone; if a flush takes a millisecond, 246 and 399.

## One flush a commit

A database made with `Flushes::One` (`dbsh --one-flush`; `pager/interface.md` says what it gives up) beside the default, 2026-12-22, 20000 rows, from the tables at the end,
where it is *ours, one flush*.

| operation | two flushes | one flush | SQLite, WAL |
|---|---|---|---|
| INSERT, own transaction: us, KiB, flushes | 143, 15, 2.01 | 105, 7.2, 1.00 | 70, 9.5, 1.01 |
| UPDATE by key, own transaction | 225, 22, 2.01 | 120, 14, 1.01 | 63, 5.9, 1.00 |
| DELETE by key, own transaction | 214, 15, 2.00 | 100, 7.5, 1.00 | 67, 9.8, 1.01 |
| commits/s, one writer | 5258 | 9320 | 14008 |
| commits/s, a flush takes 1 ms longer: 1 writer | 399 | 789 | 790 |
| 4 writers | 1344 | 2403 | 728 |
| 8 writers | 2424 | 3780 | 540 |
| 32 writers | 4141 | 5069 | 271 |
| opening an empty database: ms, writes | 5, 13 | 17, 2062 | 0.1, 0 |
| opening after 20000 rows and 200 commits | 16, 26 | 61, 2251 | 1.3, 0 |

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
| load all, 1000 rows a transaction | ours | 1 | 15528 | 1217 | 0 | 138 | 0 | 552 | 4.00 |
| load all, 1000 rows a transaction | ours, one flush | 1 | 11681 | 1107 | 0 | 156 | 0 | 624 | 2.00 |
| load all, 1000 rows a transaction | SQLite, WAL | 1 | 3371 | 650 | 0 | 144 | 0 | 289 | 2.00 |
| load all, 1000 rows a transaction | SQLite, rollback journal | 1 | 4251 | 1406 | 4.00 | 34 | 72 | 329 | 6.00 |
| SELECT by primary key | ours | 20000 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | ours, one flush | 20000 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, WAL | 20000 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, rollback journal | 20000 | 4 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| SELECT by index | ours | 20000 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | ours, one flush | 20000 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, WAL | 20000 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, rollback journal | 20000 | 5 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours | 5000 | 51 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours, one flush | 5000 | 41 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, WAL | 5000 | 23 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, rollback journal | 5000 | 24 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours | 20 | 587 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours, one flush | 20 | 594 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, WAL | 20 | 71 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, rollback journal | 20 | 60 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours | 1000 | 217 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours, one flush | 1000 | 205 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, WAL | 1000 | 41 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, rollback journal | 1000 | 40 | 0 | 1.00 | 0 | 0 | 0 | 0 |
| INSERT, own transaction | ours | 2864 | 140 | 105 | 0.00 | 3.12 | 0.13 | 13 | 2.00 |
| INSERT, own transaction | ours, one flush | 4278 | 94 | 56 | 0.00 | 1.11 | 0.12 | 4.91 | 1.00 |
| INSERT, own transaction | SQLite, WAL | 5000 | 69 | 59 | 0.07 | 4.31 | 0.07 | 8.94 | 1.01 |
| INSERT, own transaction | SQLite, rollback journal | 839 | 477 | 388 | 2.00 | 11 | 3.08 | 25 | 3.00 |
| UPDATE by key, own transaction | ours | 2741 | 146 | 108 | 0.00 | 3.22 | 0.18 | 14 | 2.00 |
| UPDATE by key, own transaction | ours, one flush | 3569 | 112 | 57 | 0.00 | 1.21 | 0.19 | 5.58 | 1.00 |
| UPDATE by key, own transaction | SQLite, WAL | 5000 | 52 | 41 | 0.06 | 2.00 | 0.06 | 4.27 | 1.00 |
| UPDATE by key, own transaction | SQLite, rollback journal | 948 | 422 | 346 | 2.00 | 8.00 | 2.00 | 17 | 3.00 |
| DELETE by key, own transaction | ours | 1000 | 147 | 111 | 0.00 | 3.10 | 0.16 | 13 | 2.00 |
| DELETE by key, own transaction | ours, one flush | 1000 | 101 | 49 | 0.00 | 1.19 | 0.28 | 5.88 | 1.01 |
| DELETE by key, own transaction | SQLite, WAL | 1000 | 55 | 45 | 0.15 | 4.44 | 0.15 | 9.53 | 1.01 |
| DELETE by key, own transaction | SQLite, rollback journal | 845 | 473 | 387 | 2.00 | 12 | 3.19 | 26 | 3.00 |
| 100 UPDATEs, one transaction | ours | 200 | 1584 | 193 | 0 | 4.13 | 0 | 17 | 2.00 |
| 100 UPDATEs, one transaction | ours, one flush | 200 | 1567 | 123 | 0 | 2.37 | 0 | 9.46 | 1.00 |
| 100 UPDATEs, one transaction | SQLite, WAL | 200 | 351 | 136 | 0.83 | 56 | 0.83 | 116 | 1.07 |
| 100 UPDATEs, one transaction | SQLite, rollback journal | 200 | 1064 | 707 | 2.00 | 88 | 29 | 230 | 3.00 |

### SQL, 20000 rows of 100 bytes with one index

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| load all, 1000 rows a transaction | ours | 1 | 200221 | 21611 | 2.00 | 2383 | 1257 | 14560 | 48 |
| load all, 1000 rows a transaction | ours, one flush | 1 | 189545 | 24921 | 2.00 | 2691 | 1135 | 15304 | 26 |
| load all, 1000 rows a transaction | SQLite, WAL | 1 | 51247 | 13720 | 552 | 2397 | 552 | 7028 | 23 |
| load all, 1000 rows a transaction | SQLite, rollback journal | 1 | 89400 | 26122 | 40 | 1804 | 1198 | 7158 | 60 |
| SELECT by primary key | ours | 20000 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | ours, one flush | 20000 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, WAL | 20000 | 3 | 0 | 0.14 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, rollback journal | 20000 | 6 | 0 | 1.14 | 0 | 0 | 0 | 0 |
| SELECT by index | ours | 20000 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | ours, one flush | 20000 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, WAL | 20000 | 4 | 0 | 0.24 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, rollback journal | 20000 | 5 | 0 | 1.24 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours | 5000 | 44 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours, one flush | 5000 | 57 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, WAL | 5000 | 24 | 0 | 0.53 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, rollback journal | 5000 | 25 | 1 | 1.53 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours | 20 | 6160 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours, one flush | 20 | 8695 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, WAL | 20 | 527 | 3 | 2.65 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, rollback journal | 20 | 539 | 3 | 3.65 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours | 1000 | 237 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours, one flush | 1000 | 325 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, WAL | 1000 | 72 | 13 | 18 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, rollback journal | 1000 | 85 | 13 | 19 | 0 | 0 | 0 | 0 |
| INSERT, own transaction | ours | 2797 | 143 | 104 | 0.00 | 3.33 | 0.45 | 15 | 2.01 |
| INSERT, own transaction | ours, one flush | 3828 | 105 | 60 | 0.00 | 1.38 | 0.42 | 7.20 | 1.00 |
| INSERT, own transaction | SQLite, WAL | 5000 | 70 | 60 | 0.19 | 4.36 | 0.18 | 9.49 | 1.01 |
| INSERT, own transaction | SQLite, rollback journal | 667 | 600 | 453 | 2.08 | 11 | 3.18 | 26 | 3.00 |
| UPDATE by key, own transaction | ours | 1786 | 225 | 157 | 0.01 | 4.29 | 1.29 | 22 | 2.01 |
| UPDATE by key, own transaction | ours, one flush | 3322 | 120 | 69 | 0.01 | 2.27 | 1.31 | 14 | 1.01 |
| UPDATE by key, own transaction | SQLite, WAL | 5000 | 63 | 55 | 0.66 | 2.00 | 0.47 | 5.90 | 1.00 |
| UPDATE by key, own transaction | SQLite, rollback journal | 623 | 643 | 480 | 2.28 | 8.00 | 2.00 | 17 | 3.00 |
| DELETE by key, own transaction | ours | 1000 | 214 | 152 | 0.00 | 3.54 | 0.30 | 15 | 2.00 |
| DELETE by key, own transaction | ours, one flush | 1000 | 100 | 57 | 0.00 | 1.51 | 0.37 | 7.52 | 1.00 |
| DELETE by key, own transaction | SQLite, WAL | 1000 | 67 | 58 | 0.29 | 4.44 | 0.22 | 9.80 | 1.01 |
| DELETE by key, own transaction | SQLite, rollback journal | 628 | 638 | 484 | 2.01 | 12 | 3.19 | 26 | 3.00 |
| 100 UPDATEs, one transaction | ours | 109 | 3672 | 1072 | 0.22 | 75 | 69 | 578 | 2.29 |
| 100 UPDATEs, one transaction | ours, one flush | 102 | 3930 | 1206 | 0.32 | 109 | 87 | 786 | 1.32 |
| 100 UPDATEs, one transaction | SQLite, WAL | 200 | 1116 | 730 | 50 | 183 | 40 | 526 | 1.25 |
| 100 UPDATEs, one transaction | SQLite, rollback journal | 164 | 2447 | 1809 | 12 | 279 | 92 | 739 | 3.00 |

### Keys and values, 20000 entries of 16 + 100 bytes

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| get | ours | 20000 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| get | SQLite, WAL | 20000 | 2 | 0 | 0.30 | 0 | 0 | 0 | 0 |
| scan 100 entries | ours | 5000 | 25 | 0 | 0 | 0 | 0 | 0 | 0 |
| 100 seeks in order | ours | 3382 | 118 | 0 | 0 | 0 | 0 | 0 | 0 |
| scan 100 entries | SQLite, WAL | 5000 | 33 | 2 | 1.31 | 0 | 0 | 0 | 0 |
| put and commit | ours | 2434 | 164 | 134 | 0.00 | 3.72 | 0.90 | 18 | 2.01 |
| 100 lazy commits, one sync | ours | 50 | 2081 | 551 | 0.08 | 40 | 28 | 271 | 2.24 |
| put and commit | SQLite, WAL | 5000 | 76 | 69 | 0.95 | 2.14 | 0.66 | 6.92 | 1.00 |

### Opening after a crash, to the first answer

| engine | rows | commits since | ms | reads | writes | flushes |
|---|---|---|---|---|---|---|
| ours | 0 | 0 | 4.53 | 13 | 13 | 7 |
| ours, one flush | 0 | 0 | 17.34 | 12 | 2062 | 8 |
| SQLite, WAL | 0 | 0 | 0.14 | 6 | 0 | 0 |
| ours | 0 | 200 | 17.42 | 224 | 29 | 7 |
| ours, one flush | 0 | 200 | 36.33 | 223 | 2081 | 8 |
| SQLite, WAL | 0 | 200 | 0.44 | 218 | 0 | 0 |
| ours | 2000 | 0 | 12.82 | 110 | 109 | 7 |
| ours, one flush | 2000 | 0 | 34.44 | 125 | 2174 | 8 |
| SQLite, WAL | 2000 | 0 | 0.35 | 68 | 0 | 0 |
| ours | 20000 | 0 | 88.92 | 996 | 986 | 7 |
| ours, one flush | 20000 | 0 | 57.66 | 187 | 2234 | 8 |
| SQLite, WAL | 20000 | 0 | 1.06 | 623 | 0 | 0 |
| ours | 20000 | 200 | 15.66 | 190 | 26 | 7 |
| ours, one flush | 20000 | 200 | 61.49 | 396 | 2251 | 8 |
| SQLite, WAL | 20000 | 200 | 1.34 | 835 | 0 | 0 |

### Threads, 20000 rows

Every write is an UPDATE by key in a transaction of its own, every read a SELECT by key on a snapshot of its own.

| a flush takes longer by | writers | readers | engine | commits/s | reads/s | flushes a commit |
|---|---|---|---|---|---|---|
| 0 us | 1 | 0 | ours | 5258 |  | 2.00 |
| 0 us | 1 | 0 | ours, one flush | 9320 |  | 1.00 |
| 0 us | 1 | 0 | SQLite, WAL | 14008 |  | 1.00 |
| 0 us | 2 | 0 | ours | 8314 |  | 1.00 |
| 0 us | 2 | 0 | ours, one flush | 8031 |  | 0.51 |
| 0 us | 2 | 0 | SQLite, WAL | 13757 |  | 1.00 |
| 0 us | 4 | 0 | ours | 8163 |  | 0.50 |
| 0 us | 4 | 0 | ours, one flush | 9878 |  | 0.25 |
| 0 us | 4 | 0 | SQLite, WAL | 14559 |  | 1.00 |
| 0 us | 8 | 0 | ours | 9489 |  | 0.28 |
| 0 us | 8 | 0 | ours, one flush | 10130 |  | 0.14 |
| 0 us | 8 | 0 | SQLite, WAL | 13297 |  | 1.00 |
| 0 us | 32 | 0 | ours | 5923 |  | 0.07 |
| 0 us | 32 | 0 | ours, one flush | 6195 |  | 0.03 |
| 0 us | 32 | 0 | SQLite, WAL | 10242 |  | 1.00 |
| 0 us | 0 | 1 | ours |  | 204243 |  |
| 0 us | 0 | 1 | ours, one flush |  | 216751 |  |
| 0 us | 0 | 1 | SQLite, WAL |  | 278361 |  |
| 0 us | 0 | 4 | ours |  | 417201 |  |
| 0 us | 0 | 4 | ours, one flush |  | 420494 |  |
| 0 us | 0 | 4 | SQLite, WAL |  | 322657 |  |
| 0 us | 1 | 1 | ours | 5819 | 115952 | 2.00 |
| 0 us | 1 | 1 | ours, one flush | 7500 | 63157 | 1.00 |
| 0 us | 1 | 1 | SQLite, WAL | 11490 | 176578 | 1.00 |
| 0 us | 1 | 4 | ours | 3042 | 152980 | 2.00 |
| 0 us | 1 | 4 | ours, one flush | 3204 | 154939 | 1.00 |
| 0 us | 1 | 4 | SQLite, WAL | 6440 | 256026 | 1.01 |
| 0 us | 4 | 4 | ours | 1666 | 315427 | 0.53 |
| 0 us | 4 | 4 | ours, one flush | 1536 | 324134 | 0.26 |
| 0 us | 4 | 4 | SQLite, WAL | 6106 | 228599 | 1.01 |
| 1000 us | 1 | 0 | ours | 399 |  | 2.00 |
| 1000 us | 1 | 0 | ours, one flush | 789 |  | 1.00 |
| 1000 us | 1 | 0 | SQLite, WAL | 790 |  | 1.00 |
| 1000 us | 2 | 0 | ours | 679 |  | 1.06 |
| 1000 us | 2 | 0 | ours, one flush | 1344 |  | 0.52 |
| 1000 us | 2 | 0 | SQLite, WAL | 751 |  | 1.00 |
| 1000 us | 4 | 0 | ours | 1344 |  | 0.52 |
| 1000 us | 4 | 0 | ours, one flush | 2403 |  | 0.26 |
| 1000 us | 4 | 0 | SQLite, WAL | 728 |  | 1.00 |
| 1000 us | 8 | 0 | ours | 2424 |  | 0.27 |
| 1000 us | 8 | 0 | ours, one flush | 3780 |  | 0.14 |
| 1000 us | 8 | 0 | SQLite, WAL | 540 |  | 1.00 |
| 1000 us | 32 | 0 | ours | 4141 |  | 0.07 |
| 1000 us | 32 | 0 | ours, one flush | 5069 |  | 0.03 |
| 1000 us | 32 | 0 | SQLite, WAL | 271 |  | 1.00 |
| 1000 us | 1 | 1 | ours | 399 | 214886 | 2.01 |
| 1000 us | 1 | 1 | ours, one flush | 780 | 209327 | 1.00 |
| 1000 us | 1 | 1 | SQLite, WAL | 800 | 246745 | 1.00 |
| 1000 us | 1 | 4 | ours | 246 | 362978 | 2.00 |
| 1000 us | 1 | 4 | ours, one flush | 397 | 351692 | 1.01 |
| 1000 us | 1 | 4 | SQLite, WAL | 709 | 295672 | 1.00 |
| 1000 us | 4 | 4 | ours | 710 | 326953 | 0.52 |
| 1000 us | 4 | 4 | ours, one flush | 980 | 318244 | 0.27 |
| 1000 us | 4 | 4 | SQLite, WAL | 653 | 233272 | 1.00 |
