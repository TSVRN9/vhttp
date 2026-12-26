# Second round: savepoints, commits that run again, page checks, the cursor

At `fb9e672a` (`phase-db-lead`) and, for the cursor, `7d990c63` (`phase-db-cursor`). Worst first. *Verifies* means: the change was made in a scratch copy, one at a time, and the whole
crate still passes (rlimit 4, seed 0). Times are release builds of `dbsh` on a file.

**Verdict.** No wrong answer, no anomaly and no lost commit was found: a COMMIT that runs its statements again is serializable, by `run(a.tables(), script)` and in every run below. What is weak is what
surrounds it: `TooBig` needs no cause, so half of what the first round asked for (Q3, K1, K10) is still not said of SQL, and one check of UNIQUE makes ordinary statements quadratic under a bound that calls them linear.

**Again at `5c0fea41`** (`phase-db-lead2`; its code is that of `phase-db-cursor` at `c707a48c`, only documents differ). Everything below stands:

| | at `5c0fea41` |
|---|---|
| U1, both changes; U3 | verify, 181 and 0 errors each |
| U2 | 2000 rows 0.60 s, 4000 rows 3.3 s |
| U4, U6, U7, U8 | the code they speak of is unchanged |
| U5 | the same code as where it was tried |
| the table at the end; `db-stress`, seeds 920000 to 920039 | the same answers; 0 differences |
| X3, `DROP TABLE` | closed, by measurement: 4000, 8000, 16000 rows with a UNIQUE index in 0.10, 0.16, 0.36 s |

That merge kept older documents than the code it took: `answers.md` calls X3 open, `next.md` calls the cursor's work unfinished. Merging `c707a48c` brings the right ones.

## Findings

### U1. High: `TooBig` needs no cause, so a database that refuses every statement meets the contract

`Sql::because` (`kvdb/src/session.rs:257`) has the clause `e is TooBig`, alone. It comes from `stmt.rs:82`, `again.rs:259` and `SqlMap::inv` (`sql.rs:278`), which say `e is TooBig || faulty()`. Both verify:

| change | verifies |
|---|---|
| `statement` answers `Err(TooBig)` to every text that parses, `SELECT` too | yes, 179 and 0 errors |
| `again` always answers `Err(TooBig)`: every COMMIT that others overtook fails | yes, 179 and 0 errors |

`answers.md` says of K1, K10 and Q3 "*Proved* .. every `Err` has a cause". That holds of `api` and of `finish` (`refused`), not of `Sql::run`. The second change is worse than it looks: `answered` proves that `Conflict` is
given only if an answer differs, and `TooBig` is the way round it. Smallest honest case, on the program as it is:

    t(k TEXT PRIMARY KEY, v TEXT) has ('a', 'x')
    a: BEGIN; UPDATE t SET k = v WHERE k = 'a'  -> 1 row     b: UPDATE t SET v = <600 bytes> WHERE k = 'a'     a: COMMIT -> TooBig

Here `sem` gives the same answer again, and the failure is the key of 600 bytes. Right, but no clause tells it from the two changes above.

Do: an `Err` of `put` says that this key or value is too long (`OrderedMap::put`); `exec::execute` says that the entry was one of a row, a schema or an index entry that the statement makes; `because` then has
`e is TooBig && (such an entry exists)` in place of `e is TooBig`. Owner: `phase-db-lead2` (`because`, `sql.rs`), with `phase-db-sql2` for `execute` and `phase-db-cursor` for `map.rs`.

### U2. High: UPDATE of a UNIQUE column, and DELETE with INSERT in one transaction, are quadratic, and the bound says linear

`uniq::clashes_exec` (`query/src/uniq.rs`) asks with `m.seek(c)` for the first entry at or after the new columns, with no upper end. If the transaction has deleted the entries that come after, the store walks over all
of them, for each row. An UPDATE takes all old rows out before it puts the new ones in, so it does that to itself. `t(id INT PRIMARY KEY, u INT UNIQUE)`, `u = id`:

| rows | 2000 | 4000 | 8000 |
|---|---|---|---|
| `UPDATE t SET u = u - 10 * rows` (down; the constant written out) | 1.9 s | 8.7 s | **32 s** |
| the same up | 0.24 s | 0.57 s | 1.2 s |
| down, without UNIQUE | 0.07 s | 0.18 s | 0.62 s |
| `BEGIN; DELETE FROM t;` then each INSERT of 500 rows with smaller `u` | 0.54 s | 1.2 s | 2.6 s |

The last row is for one INSERT and grows with the table, so loading a table again is quadratic too. `cost` promises `1 + scan + h + 5hk` reads, and `semantics.md` "at most one read for each index". Both are true and count a `seek` as one entry
(`meter.rs`: "each reads one entry"); it may pass any number. K12 again, from a caller nobody had looked at. On `phase-db-cursor` it is still there (2000 rows 0.57 s, 4000 rows 2.9 s), and there `read_over` does say it: `pages <= deep * (1 + left(from))`.

Do: read only what can clash, `m.chunk(c, cap_exec(c), 1)`. Tried on `phase-db-cursor`, compiled and not proved: 2000, 4000, 8000 rows in 0.08, 0.17, **0.33 s**. The same range then also is all that the transaction observes.
Owner: `phase-db-sql2`, after `chunk` is merged.

### U3. Medium: "a transaction that wrote nothing never conflicts" is in the prose only

The head of `session.rs`, line 10. `answered` says `x is Conflict ==> run(a.tables(), script) is None`, which is as true of a reader. Change `commit` (`session.rs:996`) to `if self.db.is_newest(t)`, so that readers are run again too: verifies, 179 and
0 errors. Smallest case: `BEGIN; SELECT n FROM t`, another connection changes `n`, COMMIT answers `Conflict`. With it goes what the savepoints are for: that a failed statement leaves a reader a reader is not in any
`ensures` of `Sql`. The program does it right (run: only an INSERT that failed, the row that stood in its way deleted meanwhile, COMMIT is `Done`).

Do: in `answered`, `x is Conflict ==> exists|i: int| 0 <= i < script.len() && (script[i].out matches Ok(o) && !(o is Rows))`: some statement was answered `Done` or `Count`. It follows from `reads_only` kept by `step`.
Owner: `phase-db-lead2`.

### U4. Medium: a transaction that only reads keeps every row it was ever given

`note` copies each answer into the connection, to compare at COMMIT. A reader is never run again unless it writes later. 20,000 rows of 50 bytes, the same `SELECT * FROM t`:

| | most memory |
|---|---|
| 200 times, outside a transaction | 12 MB |
| 20 times between BEGIN and COMMIT | 67 MB |
| 200 times between BEGIN and COMMIT | **589 MB** |

The head of `session.rs` says that answers are kept, not that a reader pays, and `Cost::peak` ("rows in memory .. beyond the result") ends at the statement. Do: `BEGIN READ ONLY`, which keeps nothing and refuses to write, is the established way; or
a limit after which the transaction can no longer be run again and conflicts, which has to be said in `answered`. At least a line in `semantics.md`. Owner: `phase-db-lead2`.

### U5. Medium: what the cursor saves is claimed for `Kv` and lost above it

`Kv::chunk` bounds its pages and says how far a batch goes. `TxnDb::chunk` and `OrderedMap::chunk` say "at most `most`" and "at least one". Both verify:

| change | verifies |
|---|---|
| `TxnDb::chunk` reads batches of one entry (`read_over(.., 1)`), so a walk is a descent for each row again | yes, 251 and 0 errors |
| `TreeKv::chunk` first scans the whole database, then answers | yes, 261 and 0 errors |

The second: `Outline::pages` is a ghost number the implementation fills in, from one `Reader`; nothing ties it to the pager's own count or the device. The sentence at `OrderedMap::chunk`, "searches once for each call, not for each entry", is therefore not a claim.
`next.md` of `phase-db-cursor` says the first half itself ("bound the calls and not the pages of a walk"); the second is new.
Do: state the pages against a counter that only the pager can move, as `Meter` does for `reads`; and hand `read_over`'s bound through `TxnDb::chunk`. Owner: `phase-db-cursor`.

### U6. Medium: the work bounds do not reach SQL

`execute_on` promises `paid(.., cost(..))`. `execute_stmt` (`query/src/exec.rs:1314`), the one that `dbkv::stmt` calls, has only `base` and `ran` in its `ensures`, and `Sql::run` says nothing of cost. By reading, not run. Nor does any document say that a COMMIT
after others costs all statements of the transaction a second time in the bound's own terms. Do: `paid` in `execute_stmt` at least. Owners: `phase-db-sql2`, `phase-db-lead2`.

### U7. Low: outside a transaction an error may have any name

`refused` in `because` does not look at `e`. In `alone`, answer `Corrupt` in place of `finish`'s error: verifies, 179 and 0 errors. So "the statement was too big for the log" may be told as "a page is damaged". For `Io` only COMMIT has `e is Io ==> faulty()`,
and no clause says what `Fail::Store` does in prose, "`Io`: the database is dead". Do: name the error in each case (`e is TooBig || e is Full` for `refused`; `e is Io ==> b.dead()`). Owner: `phase-db-lead2`.

### U8. Low: `place::lemma_refused` is about pages outside the log, and about `redo`

It says that recovery finds nothing at a misplaced block. It does not speak of the log's blocks (`log::lemma_misplaced` says that their checksum is wrong, not what `open` answers), nor of `open`. The program does better than it says: ten
commits, then one block of the log written over another, seven pairs, the head and the last block among them: `open` refuses all seven. Do: say in `place` that the log's blocks are left out. Owner: `phase-db-onefile`.

The mirror of the log, versions of pages and the size in the root (`dd907aed`) are a design so far; there was nothing to attack.

## Looked for and not found

Two connections; A's transaction, what B commits inside it, A's COMMIT. All as serial execution has it.

| case | COMMIT |
|---|---|
| write skew: each counts the rows with `n > 0`, each sets one to 0 | `Conflict` |
| a row that B adds inside a `LIMIT`; past the `LIMIT` | `Conflict`; `Done` |
| ORDER BY with ties, `LIMIT 1`, B adds a row that ties (ties are in key order, so the answer is one) | `Conflict` |
| `Ok` that would be `Unique`; `Unique` that would be `Ok` | `Conflict`, both |
| `DivisionByZero` that would be `OutOfRange` | `Conflict` |
| `Unique` by the key that would be `Unique` by an index | `Done`: `sem` has one error for both, so the client was told the truth |
| `SELECT MAX(id)`, then INSERT of the next, twice | `Conflict` |
| `n = n + 1` by both, nobody looks | `Done`, both are counted |
| a value changed and changed back; NULL set to NULL; an index made meanwhile | `Done` |
| the table dropped meanwhile | `Conflict` |

- `db-stress`, seeds 900000 to 900059, 2000 steps each, 519 power cuts and 132 in recovery: 0 differences. The same for 910000 to 910059 on `phase-db-cursor`.
- Savepoints, by reading: `Undo(n)` keeps what was read in the read set; a second `undo` without a new savepoint goes to the same place; `wrote` leaves out what was taken back, so a `Conflict` is never blamed on it.
- No starvation inside COMMIT: `run` has the database to itself, so running again ends in an answer. Across retries progress is not claimed, and `architecture.md` says so.
- A crash while COMMIT runs statements again: they run in a transaction that has not committed, `crash_safe` covers it.
