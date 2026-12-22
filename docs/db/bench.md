# Benchmark against SQLite

`cargo build --release -p db-cli --features sqlite`, then `target/release/db-bench DIR [ROWS..]` (about half a minute a size; it needs the
system's libsqlite3). Measured on phase-db-cursor's code, 2026-12-22.

**How.** Both on files in one directory, SQLite 3.45.1 with `synchronous=FULL`, both with their default cache (ours 8 MiB, SQLite's 2). Every SQL
text is parsed anew by both. An operation is repeated for 0.4 s. *Reads*, *writes* and *flushes* are calls on the file, counted by a wrapper around
`Disk` and by a VFS around SQLite's; temporary files, which SQLite never flushes, are left out. SQLite writes a log frame in two calls, header and page.

**The times are this machine's** (4 virtual CPUs at 2.3 GHz), and its drive answers a flush in 30 to 60 us, faster than most: on a consumer SSD a flush costs
0.5 to 5 ms and is all that counts in a commit. So read commits by their flushes, everything else by its time.

## The three worst costs

**1 and 2 were these, and are gone** (`phase-db-cursor`): each row of a scan was a new search from the root, done twice, and each page looked at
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

What is left of a scan is the row: decoding it, evaluating, copying its values out. The whole table is 20 times SQLite's time, 100 rows by key 3 times, a SELECT by key twice,
a `get` the same.

**3. A commit flushes twice and writes whole pages** (2 flushes and 24 KiB for one row; SQLite 1 and 9). `Log::append` writes the
record's blocks, flushes (`log.rs:1279`), then rewrites the last block of the record before with the flag that says another follows, and flushes again (1323), because the premise lets any byte in flight be old or
new and claims nothing for checksums. So on a drive where flushes count, a commit takes twice SQLite's time whatever else is done. The record holds each
changed page in full (4100 bytes, `vol.rs:1095`), in blocks no other commit shares. *Fix:* not in the code alone. One flush needs a premise that a
torn record fails its checksum, which SQLite and PostgreSQL take and `TRUSTED.md` refuses: the owner's decision. Without it, `commit_lazy` and one `sync` divide the
cost: 100 commits took 2.7 flushes.

Next after these:

- **Opening** costs what the log holds, no longer what the file does (`Sql::open` is `db::open_known`): 82 ms with 20000 rows still in the log, 16 ms with 200 commits after them; SQLite 1. It writes the log's records anew once,
  so a smaller log opens faster. `Sql::open_checked` and `dbsh --check` still read and rewrite every page in use.
- **An UPDATE of a row deletes and inserts it**, with all its index entries also when no indexed column changed (`query/semantics.md`, "Upkeep").
- **Checkpoints happen inside a commit** and write every page of the log: the page writes above are these, spread over the commits.

What is good: pages read from the device are no longer a cost once the cache is warm. On phase-db-lead at 0f66b573, without it, a SELECT by key made 7 reads and took
141 us, the whole table 1130 ms.

## Numbers

By `phase-db-cursor`, the same day; the drive was about twice as slow as in the run before (SQLite's commits show it).

### SQL, 20000 rows of 100 bytes with one index

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| load all, 1000 rows a transaction | ours | 1 | 584526 | 48792 | 3.00 | 4084 | 1978 | 24248 | 48 |
| load all, 1000 rows a transaction | SQLite, WAL | 1 | 87910 | 29423 | 552 | 2397 | 552 | 7028 | 23 |
| load all, 1000 rows a transaction | SQLite, rollback journal | 1 | 124867 | 52970 | 40 | 1804 | 1198 | 7158 | 60 |
| SELECT by primary key | ours | 20000 | 8 | 0 | 0.06 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, WAL | 20000 | 4 | 0 | 0.14 | 0 | 0 | 0 | 0 |
| SELECT by primary key | SQLite, rollback journal | 20000 | 5 | 0 | 1.14 | 0 | 0 | 0 | 0 |
| SELECT by index | ours | 20000 | 11 | 0 | 0.00 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, WAL | 20000 | 5 | 0 | 0.24 | 0 | 0 | 0 | 0 |
| SELECT by index | SQLite, rollback journal | 20000 | 6 | 1 | 1.24 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | ours | 4431 | 90 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, WAL | 5000 | 30 | 1 | 0.53 | 0 | 0 | 0 | 0 |
| SELECT 100 rows by key range | SQLite, rollback journal | 5000 | 31 | 1 | 1.53 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | ours | 20 | 12628 | 0 | 0 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, WAL | 20 | 649 | 4 | 2.65 | 0 | 0 | 0 | 0 |
| SELECT COUNT(*), SUM(k), whole table | SQLite, rollback journal | 20 | 568 | 4 | 3.65 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | ours | 991 | 404 | 0 | 0 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, WAL | 1000 | 91 | 15 | 18 | 0 | 0 | 0 | 0 |
| join, 100 rows by key | SQLite, rollback journal | 1000 | 80 | 13 | 19 | 0 | 0 | 0 | 0 |
| INSERT, own transaction | ours | 851 | 470 | 320 | 0.53 | 5.14 | 0.82 | 24 | 2.01 |
| INSERT, own transaction | SQLite, WAL | 2826 | 142 | 123 | 0.19 | 4.43 | 0.18 | 9.60 | 1.01 |
| INSERT, own transaction | SQLite, rollback journal | 300 | 1334 | 1033 | 2.18 | 12 | 3.22 | 26 | 3.00 |
| UPDATE by key, own transaction | ours | 861 | 465 | 303 | 0.84 | 5.00 | 1.64 | 27 | 2.01 |
| UPDATE by key, own transaction | SQLite, WAL | 3245 | 123 | 106 | 0.63 | 2.00 | 0.42 | 5.69 | 1.00 |
| UPDATE by key, own transaction | SQLite, rollback journal | 397 | 1009 | 778 | 2.24 | 8.00 | 2.00 | 17 | 3.00 |
| DELETE by key, own transaction | ours | 954 | 426 | 276 | 0.88 | 5.14 | 1.00 | 25 | 2.01 |
| DELETE by key, own transaction | SQLite, WAL | 1000 | 142 | 124 | 0.61 | 4.44 | 0.54 | 11 | 1.01 |
| DELETE by key, own transaction | SQLite, rollback journal | 316 | 1266 | 987 | 2.01 | 12 | 3.18 | 26 | 3.00 |
| 100 UPDATEs, one transaction | ours | 33 | 12287 | 2952 | 93 | 183 | 116 | 1196 | 2.36 |
| 100 UPDATEs, one transaction | SQLite, WAL | 200 | 1810 | 1253 | 51 | 183 | 41 | 530 | 1.27 |
| 100 UPDATEs, one transaction | SQLite, rollback journal | 97 | 4133 | 3118 | 12 | 279 | 92 | 740 | 3.00 |

### Keys and values, 20000 entries of 16 + 100 bytes

| operation | engine | runs | µs each | of it in device calls | reads | log writes | page writes | KiB written | flushes |
|---|---|---|---|---|---|---|---|---|---|
| get | ours | 20000 | 3 | 0 | 0.00 | 0 | 0 | 0 | 0 |
| get | SQLite, WAL | 20000 | 3 | 0 | 0.30 | 0 | 0 | 0 | 0 |
| scan 100 entries | ours | 5000 | 25 | 0 | 0 | 0 | 0 | 0 | 0 |
| 100 seeks in order | ours | 2392 | 167 | 0 | 0 | 0 | 0 | 0 | 0 |
| scan 100 entries | SQLite, WAL | 5000 | 31 | 2 | 1.30 | 0 | 0 | 0 | 0 |
| put and commit | ours | 1060 | 377 | 278 | 0.76 | 4.00 | 1.36 | 21 | 2.01 |
| 100 lazy commits, one sync | ours | 43 | 9305 | 2720 | 77 | 203 | 79 | 1129 | 2.84 |
| put and commit | SQLite, WAL | 3309 | 121 | 109 | 1.01 | 2.17 | 0.69 | 7.11 | 1.00 |

### Opening after a crash, to the first answer

Measured later than the rest, with other work on the 4 CPUs: the times are rough, the counts exact.

| engine | rows | commits since | ms | reads | writes | flushes |
|---|---|---|---|---|---|---|
| ours | 0 | 0 | 4.36 | 12 | 13 | 7 |
| SQLite, WAL | 0 | 0 | 0.18 | 6 | 0 | 0 |
| ours | 0 | 200 | 16.16 | 223 | 29 | 7 |
| SQLite, WAL | 0 | 200 | 0.52 | 218 | 0 | 0 |
| ours | 2000 | 0 | 14.31 | 109 | 109 | 7 |
| SQLite, WAL | 2000 | 0 | 0.26 | 68 | 0 | 0 |
| ours | 20000 | 0 | 81.93 | 995 | 986 | 7 |
| SQLite, WAL | 20000 | 0 | 0.98 | 623 | 0 | 0 |
| ours | 20000 | 200 | 15.65 | 189 | 26 | 7 |
| SQLite, WAL | 20000 | 200 | 1.30 | 835 | 0 | 0 |
