# Stress run: random SQL and power cuts against SQLite

`target/release/db-stress [FIRST_SEED [SEEDS [STEPS]]]` (built as `bench.md` says; 750 seeds of 2000 steps take 100 s on 4 CPUs), `--show SEED STEPS` for one
run in full, `--kill target/release/dbsh DIR ROUNDS` for kills of the program itself. Every difference is printed and the status is then 1.

## What runs and what is compared

- Three connections on four tables of all types, through `db_cli::shell`, the code of `dbsh`, comments and spacing included. `random.rs` writes each statement twice,
  for us and for SQLite 3.45.1: joins, groups, HAVING, ORDER BY, LIMIT, NULLs, multi-row INSERTs, UPDATEs that move keys, indexes, DROP; 1 in 12 with words dropped,
  doubled or exchanged. A quarter of the seeds has integers near 2^63, a quarter texts of up to 6000 bytes, a quarter a device whose reads fail now and then.
- **Every answer** is compared, rows in order, with SQLite's on the state the transaction began from. When a transaction commits, its statements are run again on
  the state all commits before it lead to, and must give the same answers: serializable in commit order.
- **Conflicts**: a transaction that wrote, when another that wrote has committed since it began, commits only if its statements run again get
  the answers they got; any other transaction always commits.
- **Power cuts** (`sim.rs`) after a random number of writes and flushes, in recovery too: each write in flight is there, not there, torn in two or mixed byte by byte with the old,
  as premise 2 of `TRUSTED.md` allows. Seeds with `seed / 4` odd have a database of one flush a commit. After it every table and the list of indexes must be what was committed, with or without the one commit under way.
- **A device that lies** (`db-stress --lies [FIRST_SEED [SEEDS [STEPS]]]`), worse than `TRUSTED.md` has it: it loses one write of the log, or any number of the others, and says nothing. From
  then on an answer may be an error but not a wrong one, and what opens is the last committed state. Before that, now and then a copy is opened in which one block of the log, or up to a hundred others,
  are as they were a while ago: it is refused, or it has the last state. The log is short here, or most pages would be read from it and no old one ever looked at.
  A database of one flush a commit promises nothing for its log here, so there only the other blocks are lost or old.
  A read that fails where a checkpoint needs a table ends the store with `Io`; then the same is asked as after a power cut.
- **Kills**: `dbsh` gets 300 transactions through a pipe and SIGKILL after a random answer, ROUNDS times with each kind of log. The file must hold the state after one of them, not before the last answered.

Does it notice anything? With a drive that ignores 1 flush in 20 it reported 5 of 40 seeds; with the check for conflicts in `Sql::commit` taken out, 8 of 8. With
the comparison of a page's version taken out, `--lies` reported 10 of 100.

## Result

On this branch (phase-db-onefile's code): seeds 10000 to 10749, 1.5 million steps, 6964 power cuts and 2011 more in recovery, 70593 commits, 868 of them in doubt and there
afterwards: **no difference but F1 to F3**. The same for 12 seeds of 20000 steps, for 1006 kills, and for 200 seeds on phase-db-lead at 0f66b573. No wrong answer, no lost commit, no
file that would not open.

## Findings

*(Fixed since: savepoints, and a commit that runs its statements again; `reviews/answers.md`.)* **F1. A transaction that changed nothing can be refused with `Conflict`, and can make others be.** `BEGIN; INSERT INTO t VALUES (3, 0), (1, 0)` with key 1 there already:
`Unique`, nothing changed. If another connection commits a change now, COMMIT says `Conflict`. *Cause:* a statement undoes itself by writing the old values back
(`change.rs:566`; `del_rows`), so its keys stay in the transaction's write set, as deletes of what is not there or puts of what is. `Sql::commit` (`session.rs:619`) takes a set that
is not empty (`TxnDb::is_reader`) for a transaction that wrote. If it does commit, those entries go through the log and count as a new version, so others conflict too. *Allowed* by the
contract, which speaks of the write set, and safe; common in programs that try an INSERT and go on. *Fix:* a savepoint in `TxnDb` (the write set as it was before the
statement) in place of undoing by hand, or drop writes that equal the snapshot at commit. About 1 conflict in 8 of the run was of this kind.

**F2. (Fixed: a number is that column of the result.) `ORDER BY 1` is accepted and orders by nothing.** SQLite, PostgreSQL and MySQL take a bare number for the first result column. *Cause:* `sem::order_expr`
(`sem.rs:989`) knows names of result columns only; `1` is a constant, the same for each row. The rows come in key order and nothing says that the request was ignored.
`semantics.md` does not mention it. *Fix:* the column's number, or an error for a constant in ORDER BY. An error is one line of `bind_order`, and can become the other later.
Any other difference would be loud; this one gives a wrong order silently, so it is the first to fix.

**F3. (Fixed: refused as Syntax, `grammar::chained`.) `a = b < c` means `(a = b) < c`; in SQLite `a = (b < c)`.** *Cause:* `grammar::prec` gives all comparisons and `IS` one level and lets them chain to the left; SQLite has `=` and `IS`
below `<`; PostgreSQL has one level and refuses a chain. Only expressions that compare a boolean are concerned, the others fail in the type check. *Fix:* refuse the chain, as
PostgreSQL does: `prec_ok` with a strict inequality on the left as well. No statement that has parentheses changes.

**F4. In `t JOIN u ON a > 1 JOIN v ON ..` SQLite looks for `a` in `v`, too,** and calls it ambiguous if `v` has one. Ours looks in the tables joined so far, as the standard and PostgreSQL do. No fix is
needed; the run counts it apart. (Found by `db-stress --lies`, seed 80083.)

**By design**, and set apart by the run (`query/semantics.md`, "Decisions"): overflow and division by zero are errors here, a REAL or NULL there; SQLite's SUM fails when a partial sum
overflows, ours only when the total does; uniqueness is checked at the end of an UPDATE; index names belong to their table. That an overflow we report is one is checked only as far as
numbers large enough for it were in the tables.

**Three more that were none** (`--lies 30000 1500 2000`): 30862 is F4, 30024 the check of uniqueness at the end of an UPDATE, and in 30364 the planted loss of a write came in the run's very last `open`,
which rightly said `Corrupt`; the program now knows that case.

**One difference that was none.** A kill run ended with a table one `UPDATE t3 SET q = q * q` behind SQLite. It came back at the same round each time; the statement had made numbers of 10^20 in
other rows, which SQLite keeps as REAL and we refuse, so the whole UPDATE had not happened. The kill run now keeps its numbers small; the 1006 kills are with that.

## Not covered

Threads (`db/guard/tests`), files over some megabytes, a full device (`db/cli/tests/shell.rs` has one), damage that no crash explains, parameters `$n`, and a real
drive losing power: `sim.rs` is the premise, not a drive.
