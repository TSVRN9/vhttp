# Query layer: semantics and design

`src/sem.rs` defines what a statement means, on top of `val.rs` (values), `ast.rs`, `grammar.rs` and `lex.rs` (texts). Those five
files are what a user of the layer has to believe; everything else is proved against them. The meaning is a function: one result,
one error, one row order.

## Values

`NULL < FALSE < TRUE < integers < texts`; integers are 64-bit; texts are byte strings compared byte by byte. This one total order is
used by ORDER BY, MIN/MAX, GROUP BY and primary keys. Comparison operators in expressions give NULL when a side is NULL.

## Statements

`CREATE TABLE` (with `NOT NULL`, `PRIMARY KEY`, `UNIQUE`, `DEFAULT`, `CHECK`, `REFERENCES`, `FOREIGN KEY`), `DROP TABLE`, `ALTER TABLE t ADD [COLUMN] c`, `.. RENAME TO u`, `.. RENAME [COLUMN] a TO b`, `.. DROP [COLUMN] a`, `CREATE [UNIQUE] INDEX i ON t (cols)`, `DROP INDEX i ON t`, all four CREATE and DROP with `IF [NOT] EXISTS`, `INSERT .. VALUES`, `INSERT .. SELECT`, both with `ON CONFLICT [(cols)] DO NOTHING` or `DO UPDATE SET .. [WHERE ..]`, `SELECT`, `UPDATE`, `DELETE`, and `RETURNING` after all that write rows; `SELECT` has inner joins (comma, `[INNER] JOIN .. ON`, `CROSS JOIN`), `{LEFT | RIGHT | FULL} [OUTER] JOIN .. ON`, `WHERE`,
`GROUP BY`, `HAVING`, `COUNT/SUM/AVG/MIN/MAX`, `COUNT/SUM/AVG(DISTINCT x)`, `ORDER BY`, `LIMIT .. OFFSET`; expressions have `[NOT] BETWEEN`, `[NOT] IN (list)`, `[NOT] LIKE`,
`CASE` in both forms, `SELECT DISTINCT`, `UNION [ALL]`, `COALESCE`, `NULLIF`, `ABS`, `LENGTH`, `LOWER`, `UPPER`, `TRIM`, `LTRIM`, `RTRIM`, `SUBSTR(t, from [, length])` (also `SUBSTRING`), `REPLACE`, `||`, `CAST(x AS type)`; parameters are `$1`, `$2`, ... The grammar is a printer
(`y_*`: the tokens a tree stands for) with conditions (`wf_*`: precedence, nesting at most 200). `parse` finds the tree of a
text or shows there is none, and no text has two (`lemma_unambiguous`).

## Decisions

| decision | why |
|---|---|
| Static types, checked before any row is read | PostgreSQL's rule, not SQLite's: a type error does not depend on the data |
| Errors, not NULL or wrap-around, for overflow and division by zero | PostgreSQL's rule; nothing is lost silently |
| `FALSE AND error` is FALSE, `TRUE OR error` is TRUE, in either order | conjuncts can be reordered and used to narrow scans without changing a result; standard SQL leaves this open |
| The conjuncts of a condition count one by one: a row is out as soon as one is FALSE or NULL, even if another fails (`holds`) | PostgreSQL's list of quals; without it a scan by an index on `n` for `n > 0` could not skip the rows whose `n` is NULL. A NULL inside `OR` or `NOT`, or in a SELECT list, still meets the error |
| `x BETWEEN a AND b` is `x >= a AND x <= b`, `x IN (a, b)` is `x = a OR x = b`, `CASE x WHEN a` is `CASE WHEN x = a`, also in the result of binding | the standard's definitions; so BETWEEN bounds a scan of an index with nothing more to prove. IN does not: it reads the table, or what another conjunct leaves |
| The operand `x` of these three cannot hold one of them (`SqlErr::TooMany`) | it is copied for each `a`, and copies of copies would let a short text ask for exponential work (`sem::repeats`) |
| DISTINCT groups the result rows by all they have (`sem::unrepeated`), so without ORDER BY they come sorted; an ORDER BY key must be one of the selected expressions (`SqlErr::NotGrouped`) | nothing new to trust or to run; the standard's rule, as in PostgreSQL. SQLite takes the key of some row |
| Without a LEFT, RIGHT or FULL JOIN, FROM is the cross product and ON a part of WHERE. From the first of them on, tables are joined one by one, in the order written (`sem::join_steps`) | the first form leaves the most freedom to the scan; the second says plainly which row is without a partner |
| A RIGHT JOIN adds at the end, in key order, the rows of its table that are behind none of the joined rows (`sem::alone`), a FULL JOIN is both | "has no partner" said of the joined rows and not of ON, so ON is evaluated once for a pair. It is the same, as no two rows of a table are equal and none is all NULL |
| With a RIGHT or FULL JOIN nothing of WHERE is tested early (`sem::early_where`) | a row taken out before would leave its partner alone, and that adds a row. So `WHERE` then narrows no scan; written as a LEFT JOIN from the other table it does |
| With a LEFT JOIN, the conjuncts of WHERE that need only the tables so far are also tested before it and in the inner joins after it (`sem::early`) | such a row would go anyway, so `WHERE a.id = 5` reads one row of `a`. It shows only in errors: ON is not evaluated for a row that WHERE has taken out, and an error in such a conjunct counts before joining. Standard SQL leaves that open |
| SELECTs joined by `UNION` and `UNION ALL` are taken from the left (`sub::united`); without ALL the rows so far are grouped by all they have, as by DISTINCT, so they come sorted. Behind the last SELECT, ORDER BY and LIMIT are of the whole; an ORDER BY key is a number or an expression of the result's columns, which are called as in the first SELECT (`sem::bind_ending`) | the standard's order, and its rule for names. The end of a UNION is the end of a query over rows in memory, so there is nothing new to sort or to cut |
| The SELECTs of a UNION have equally many columns (`WrongCount`), of the same types (`WrongType`); a column that is NULL alone fits any type. All are bound before the first is run | PostgreSQL's rule, without its conversions |
| LIKE is case-sensitive, has no escape character, and `_` is one UTF-8 character | the standard, PostgreSQL's case rule; SQLite ignores case by default |
| Functions are no keywords, an unknown one is `SqlErr::Syntax`; `LOWER` and `UPPER` change ASCII letters only | `length` can still name a column; no tables of Unicode to trust, as in SQLite |
| `\|\|` takes two texts; a number needs a CAST. It binds as `+` does, which nothing can show, for there is no operator that takes a text and gives a number | the types stay strict; SQLite and PostgreSQL turn the number into a text |
| `CAST` goes from any type to any (`sem::to_text`, `to_int`, `to_bool`). A text that is no integer, or none of `true t 1 false f 0`, is `SqlErr::BadText`; spaces around are passed over. `CAST` is no keyword: `x AS type` is a pair that only it takes | PostgreSQL; SQLite makes 0 of a text that is no number |
| `SUBSTR` counts characters from 1, and places before the first count too, so `SUBSTR(t, -1, 3)` is the first character; a length below 0 is `OutOfRange` | PostgreSQL and the standard; in SQLite a negative place counts from the end |
| `TRIM` takes off spaces only. `REPLACE` of the empty text changes nothing, and with a NULL gives NULL | PostgreSQL; SQLite too, but there `REPLACE(x, '', NULL)` is `x` |
| A text made by `\|\|` or `REPLACE` has at most `sem::MAX_TEXT` bytes (1 GiB, as a row in the store), else `OutOfRange` | some bound has to be there: five nested REPLACE make a text of `n` bytes into one of `n^6` |
| Index names are the table's own, so `DROP INDEX` names the table | MySQL and SQL Server; no second name space, and a table's schema holds all about it |
| Only `CREATE INDEX` and `DROP INDEX` look at the indexes, but for what is UNIQUE | `blind::lemma_indexes_do_not_show`: on databases with the same rows and the same UNIQUE columns, whatever other indexes they have, any other statement has the same result, errors and row order included |
| `a = b < c`, or any comparison whose left side is a comparison (IS NULL, IN, BETWEEN and LIKE too) without parentheses, is a syntax error (`grammar::chained`); `a = b IS NULL` is `(a = b) IS NULL` | SQLite reads `a = (b < c)`, from the left it is `(a = b) < c`, and a Boolean fits both; PostgreSQL refuses the first as well |
| `ORDER BY 2` is the second column of the result (`sem::order_key`); a number out of range is `NoSuchColumn`, and any other constant orders by nothing | SQL-92 and all common engines |
| Rows come in primary-key order, ORDER BY is stable, groups come in key order, the error reported is fixed | the meaning is a function, so "exactly what the semantics says" is an equality |
| `INSERT .. SELECT` (`sem::plan_select`): the number and the types of the columns are checked before the query runs, and all its rows are there before one is put in, so it can read the table that it writes | as the static types of the rest; standard SQL |
| `ON CONFLICT` (`sem::upsert_sem`): the proposed rows go in one by one, each with the table as those before it left it, so one row can be changed twice. The count is of the proposed rows that wrote something | SQLite. PostgreSQL refuses to change a row twice in one statement; the result here is fixed by the order of the rows |
| The columns of `ON CONFLICT (cols)` are, in any order, the primary key or those of a UNIQUE index, else `NoSuchIndex`; without columns only `DO NOTHING`, for any row in the way. A row in the way in other columns only is the error `Unique` | PostgreSQL's rules and SQLite's; SQLite's `DO UPDATE` without columns has no one row that it means |
| `excluded` is a query around that has the proposed row (`sem::beside`), so `excluded.c` is a constant in `DO UPDATE`, which is an UPDATE with one more condition (`sem::agrees`); a name alone is the table's own | no second rule for names or for what an UPDATE does; `DO UPDATE` is bound once with NULLs before any row, so its errors do not depend on the rows |
| `RETURNING` gives one row for each row that the statement puts in, in the order of VALUES or the query, or of the table for UPDATE; for DELETE the rows that go. It is computed before anything is written, so its errors come before UNIQUE and FOREIGN KEY (with ON CONFLICT, whose rows are known one by one, between the two), and its subqueries see the database as it was | PostgreSQL; SQLite leaves the order and the subqueries open. The answer is another kind (`Returned`) than that of SELECT (`Rows`), which still promises that nothing was written |
| `IF NOT EXISTS` and `IF EXISTS` turn one error into `Done`: that the table or index is there, or is not (`sem::if_needed`). It is not looked at whether the one that is there is the same. DROP INDEX still needs the table | all engines. As the meaning of the statement without the words, there is nothing else to prove for it |
| `IF`, `CONFLICT`, `DO`, `NOTHING` and `excluded` are no keywords | they can still name columns and tables |
| Every table has a primary key, which is NOT NULL | the row's key in the map; there are no hidden row ids |
| Rows that have a NULL in the columns of a UNIQUE index do not clash | the SQL standard, PostgreSQL, SQLite |
| `UNIQUE` in CREATE TABLE is a UNIQUE index named `unique_1`, `unique_2`, ..: first those of columns, then those of the table | an index is what enforces it in every engine; so there is one mechanism, `DROP INDEX` lifts it, and the names are fixed by the statement |
| A `DEFAULT` is a literal, checked for its type by CREATE TABLE, one per column, before, between or after the other constraints | SQLite's rule but for the parentheses; nothing is evaluated later. It is kept in the schema's row in place of the NOT NULL flag, which moves into the type code (`layout::col_code`), so a table without one is stored as before there was any. `VALUES (DEFAULT)` is not there: leave the column out |
| A `CHECK` lets a row pass if it is TRUE or NULL; if it is FALSE, the statement fails with `Check`, and an error in it is the statement's error (`sem::check_all`). It is over one row: no parameters, subqueries or aggregates. One written at a column may read the others too | the standard; the last as in SQLite and PostgreSQL |
| A row is checked for NOT NULL, then by the CHECKs, those of the columns first, in the order written, and only then for its key; so `ON CONFLICT DO NOTHING` does not pass over a row that a CHECK refuses | PostgreSQL and SQLite |
| The CHECKs are in the schema's row as bound expressions, in prefix order, after the indexes (`layout::checks_row`). Each starts with TRUE, where an index starts with its name; behind them the foreign keys, each starting with FALSE, and the tables that refer to this one, each behind a NULL | no second place that could disagree with the schema, and the row of a table without one is what it was, so there is no new version of the format. `rel::lemma_schema_row`: a row stands for one schema only |
| A foreign key holds at the end of each statement, for the whole database (`sem::checked`, `sem::refs_ok`): each row with no NULL in the columns has a row in the other table, else the error is `ForeignKey` and nothing has changed. Rows that name each other can come and go in one statement | the standard's `NO ACTION`, which is the default. `ON UPDATE`, and `ON DELETE` with `SET NULL`, `SET DEFAULT` or `RESTRICT`, are `Syntax` |
| `ON DELETE CASCADE`: when a DELETE has taken out its rows, each row goes whose foreign key with it names a row that is not there or goes itself (`sem::falls`, `sem::cut_down`); then the other foreign keys are checked, and if one fails nothing has changed. The count and `RETURNING` are of the rows that the DELETE names. An UPDATE of a key takes nothing with it | the standard, and what PostgreSQL does. SQLite deletes row by row, and does not count a row that an earlier one of the same DELETE took with it. Said as a set and not in steps, so it does not matter in which order rows are found (`fall::lemma_fallen`). The action is in the schema's row after the columns, and `NO ACTION` writes nothing, so older schemas read as before |
| It names the primary key of the other table, all its columns in any order, or leaves them out (`NoSuchIndex` if it names other columns). The types agree (`WrongType`). The table can be the same one, and must be there (`NoSuchTable`) | PostgreSQL's rules, but for its UNIQUE columns. The primary key makes the look-up of the parent one read |
| The other table's schema lists the tables that have a foreign key to it (`SSchema::kids`), written by CREATE TABLE and DROP TABLE (`sem::adopt`, `sem::disowned`) | else a DELETE would read every schema to find out that nothing refers to the table. That the two lists agree is part of `sem::tied`, which every statement needs and keeps (`exec::lemma_sem_wf`) |
| A table that another one refers to is not dropped, one that has a foreign key or is referred to is not renamed, a column of a foreign key is not dropped, and a column that `ADD COLUMN` adds cannot have one: all `ForeignKey`. Columns can be renamed on both sides | the first is PostgreSQL's rule without `CASCADE`. The others are missing, not wanted: a foreign key names its table by name |
| `RENAME COLUMN` keeps the CHECKs, `DROP COLUMN` drops those that read the column (`sem::less_checks`), a column that `ADD COLUMN` adds cannot have one (error `Check`) | they name a column by its place. PostgreSQL drops them too, SQLite refuses. The last would need a test of every row that is there, and is still to do |
| `DROP COLUMN` takes the indexes and UNIQUEs that have the column with it (`sem::less_cols`); a column of the primary key stays (`PrimaryKey`) | PostgreSQL's rule. SQLite refuses if there is an index, but then an index that is not UNIQUE would change what a statement does, and `blind::lemma_indexes_do_not_show` says none does |
| `RENAME TO` and `DROP COLUMN` write the table anew (`reshape::rebuild`); `RENAME COLUMN` writes the schema only | a table's name is in each of its keys. A number in its place would make renaming one write, and is a new format; it is worth that only once something else needs one |
| RENAME and TO are no keywords | a column can be called `to`. `RENAME to TO b` has a name more than `RENAME TO b` |
| `ALTER TABLE .. ADD COLUMN` writes every row again with the DEFAULT (`alter.rs`); a new column can be neither PRIMARY KEY nor UNIQUE (error `Unique`; add a UNIQUE index after), and NOT NULL without a DEFAULT only if the table is empty | SQLite's rules. SQLite leaves the rows short and fills them in when they are read: that is faster, but then the bytes of a row no longer follow from the database alone (`layout::stores`) |
| An ON sees the tables joined so far and not those after it, so a name in it is ambiguous only among those | PostgreSQL and the standard. SQLite looks at all tables of the FROM |
| All that a transaction changes must fit the log, so a table can be too big to be deleted or rewritten in one statement: `TooBig`, and nothing has changed. DELETE in parts, or make the log longer (`dbsh`'s `.compact N`, `SqlFile::compact_with`) | the price of one record a transaction, which makes a COMMIT whole or not at all |
| Uniqueness is checked at the end of an UPDATE | the SQL standard; `SET id = id + 1` works (it fails in SQLite, depending on row order) |
| Without ORDER BY, LIMIT stops the query early, so an error in a later row is not reported | what engines do; stated in the semantics, not left to the executor |
| SUM fails only if the total does not fit | independent of row order |
| `AVG` of integers is an integer: the exact total by the count, rounded toward zero as by `/` (`sem::of_total`). It never fails, also when the total does not fit (`agg::total_exec`) | SQL Server's and DB2's rule. No floats, so nothing is approximate, and no new type to trust; the rest is `SUM(x) % COUNT(x)`. PostgreSQL gives a `numeric`: if there is a decimal type one day, `AVG` of that is a decimal |
| `MIN(DISTINCT x)` and `MAX(DISTINCT x)` are `Syntax` | they would be `MIN(x)` and `MAX(x)` |
| A failed statement changes nothing, by undoing its own writes | needs no savepoint from the store |

## Layout

`layout::stores`: one entry per table, `(FALSE, name) -> schema`, and one per row, `(TRUE, name, primary key) -> row`. Keys and values
are `codec::enc_vals` of a row of values: injective and order-preserving, prefix-free value by value, so a table's rows are
contiguous and in key order. Tables are keyed by name, so there is no id to allocate; renaming a table would rewrite it. The value
holds the whole row, key columns included: simpler to decode, at the cost of storing the key twice.

An index has one entry per row, `(NULL, table, index, indexed columns, primary key) -> nothing`; a long one is cut, see below. So the first byte of a key tells index
entries (1) from schemas and rows (2). The primary key makes entries of equal columns differ and leads to the row. NULLs are indexed.
The definitions (name, column numbers) are in the table's schema entry. `stores` says that the entries are exactly those of the rows,
nothing missing and nothing left over; every statement is proved to keep that, and `lemma_stores_map` that a database is held by one
map only.

## Indexes

- **Upkeep** (`entries.rs`, `store::put_row`, `del_row`). A row goes in or out together with its entries.
- **UPDATE in place** (`inplace.rs`). An UPDATE (and DO UPDATE) whose SET leaves the primary key and the columns of the UNIQUE indexes alone (`cost::quiet`)
  can make no two rows clash. It checks all new rows against the schema first, and then writes each over the old one, and of the index entries only those
  that differ: nothing is searched for, and nothing has to be undone. Whether it does is read off the statement, so the bound says it. Any other UPDATE
  takes the changed rows out and puts the new ones in, with all their entries; on a late error it does that backwards.
- **CREATE INDEX** (`index.rs`) reads the table, holds all new keys in memory, then writes them. DROP INDEX the same.
- **Scan** (`ixscan.rs`). It reads the entries in range, sorts their primary keys and fetches the rows in that order: PostgreSQL's
  bitmap scan. So rows come in primary-key order whatever they are found by, which the meaning fixes (for LIMIT, and for which error
  is first). The cost: LIMIT stops the fetching but not the reading of the range, and the keys of the range are held in memory.
  All columns of the condition being in the index does not save the fetch.
- **Choice** (`plan::choose_path`, `ways::choose_plan`). For each table, given the rows of those before it: the index or primary key with the most leading
  columns fixed to one value, then one with a range on the next column; the primary key on a tie. There are no statistics. The choice is proved
  to be harmless, not to be good; what it costs is proved (Cost).
- **The order of a join** (`order.rs`, `reorder.rs`, `pass.rs`). The tables are read in another order than the one written if fewer of them are then read
  whole for each row of those before. For each table there is one candidate, which starts with it and then takes, again and again, the first in FROM
  that the condition finds by a key or an index from the tables taken, else the first that is left. The best of those wins, and the order written on a tie. So `FROM big, small WHERE big.id = small.v` reads
  `small` once and looks up `big`. No statistics are needed for that, and there are none; which of two tables that are both read whole is the smaller is not known.
  The meaning fixes the order of the rows (by the primary keys of the tables as written), which LIMIT, SUM's overflow and ties of ORDER BY show: so the
  rows found are sorted by those keys, then go on. `reorder::lemma_reordered` proves that they are the same rows in the same places. If a row
  fails, the join is done again as written, since the first error there is the one to give. As written stays: a stage that LIMIT can stop early,
  and FROM from its first LEFT, RIGHT or FULL JOIN on.
- **IN and OR** (`ways.rs`, `gather.rs`). A conjunct that is `c IN (..)`, a list or a subquery, or an OR has choices. If each of them, together
  with the rest of the condition, gives a path that fixes a column and is better than the one path without it, the table is read by all of
  them: the primary keys that they lead to are put together, sorted, taken once each, and the rows fetched in that order (PostgreSQL's
  bitmap OR). The first such conjunct is taken, and none if the primary key is fixed whole anyway. A side of an OR that is an AND is
  no choice: one that fails can hide an error that the OR must report. `c = NULL` and an empty list lead nowhere and read nothing. The choices are
  judged and then read one at a time, so a long list takes no memory for its paths. `ways::lemma_outside_ways`: a row that no
  path leads to makes the condition false.
- An inner table of a join is found the same way for each outer row, so an index on the join column gives an index nested loop.
  SELECT, UPDATE and DELETE use the same scan.
- **Long entries** (`slots.rs`). The map takes keys of 511 bytes at most, and an indexed text can be longer. SQLite keeps the first bytes of
  such an entry in the tree and the rest on overflow pages; this does the same with what the map has. Of an entry whose columns and primary
  key take more than 232 bytes (`CUT`) the key has the first 232 and a hash (FNV-1a, 64 bits) of all, and the value has the other bytes, the
  tail. Entries that agree in both share a key, and the value lists their tails in order. Nothing in the proof trusts the hash: `stores` says
  that the entries are exactly those of the rows whatever shares a key, so a collision, also one made on purpose, costs time and never a
  wrong result. A scan compares up to the cut to find the range, then whole entries. `entries::lemma_index_keys_fit`: no key of an index is
  longer than 504 bytes, whatever the columns hold.
- That needs short names: a table's or an index's name has at most 64 bytes (`sem::MAX_NAME`, as in MySQL; PostgreSQL has 63), else
  `SqlErr::TooMany`. The limit is on CREATE; column names have none.
- The primary key itself is a key of the map, uncut: a row whose primary key does not fit is a failure of the map, not a SQL error.
- **UNIQUE** (`uniq.rs`). `table_wf` says that no two rows of a table clash in a UNIQUE index, and every statement keeps it. INSERT and
  UPDATE refuse a row with `SqlErr::Unique` exactly if the primary key or a UNIQUE index has it already (`sem::taken`), which `uniq::taken_exec`
  finds with one read of the map for each: one entry of those that begin with the new row's columns, or, if they are too long for a key, the
  list under their hash. CREATE UNIQUE INDEX on rows that clash is refused, and changes nothing; it sorts the rows' columns and compares neighbours.
- Not there: indexes on expressions, partial and covering ones.

## Execution

Nested loops, in FROM order or a better one (above), one row per table in memory. For each table, the condition's conjuncts of the form `column op e`, `e` known
from the tables before, and `column IS [NOT] NULL`, bound the leading columns of the primary key or of an index on both sides (`plan.rs`),
so a point lookup, a range scan and an index nested-loop join on such a prefix each read only their range. Compared with NULL a column is
bounded to nothing, so a NULL foreign key finds no row and reads one at most. A row outside the bounds adds
nothing, and none is read but the one that ends the range. Sorting, grouping, and the rows an UPDATE or DELETE changes are held in memory.

## Subqueries

`(SELECT ..)` as a value, `x [NOT] IN (SELECT ..)` and `EXISTS (SELECT ..)`, wherever an expression can be, one inside another too.

- **Text**: before parsing, `fold::fold` takes out each `( SELECT .. )` and leaves one token in its place, so the subqueries are a tree and each query
  owns those in it. The grammar of expressions gained one token and no recursion through SELECT, and a statement with subqueries is
  `Stmt::With { subs, main }`; one without is what it was (`fold::lemma_fold_plain`). `parse_stmt::lemma_one_text`: still at most one statement
  for a text. At most 64 subqueries.
- **One that stands alone** (`sub::known_subs`) is run once, in order, before the query around it and on the database as it was before the
  statement, whether or not its value is needed in the end: an error in it is an error of the statement, even in a CASE arm that is not
  taken. PostgreSQL runs one when it is first needed; to run all first makes the cost a sum and the result independent of the plan.
- **One that names a column of a query around it** (correlated) cannot be bound alone: it waits, and that query runs it for each row and puts
  its value behind the row in a hidden column (`sub::each_rows`). It is run for the rows that FROM gives and that meet the conjuncts of WHERE
  without such a subquery (`sub::before`), so `WHERE id = 7 AND EXISTS (..)` runs it once. A name means the nearest query that has the column, to any
  depth. Types are checked with NULL in place of the row (`sub::hidden_cols`), so whether a statement is refused does not depend on the rows.
  UPDATE and DELETE find their rows by such a SELECT (`sub::change_query`: the new values, and the row as it is) before anything is written, so a subquery
  sees the table as it was; SQLite runs those of SET between its writes, so there one that reads the table itself sees some rows changed.
  An aggregate of which all columns are of a query around it is refused (`NotGrouped`): in the standard it is an aggregate of that query.
- A value is NULL without a row, and an error with two (PostgreSQL; SQLite takes the first). `x IN` an empty list is FALSE even for NULL, and
  otherwise the three values of SQL (`sem::among`).
- **Cost** (`sub::knowns_cost`, `sub::each_cost`): of those that stand alone the sum, and the values are held, sorted, so that IN looks one up by
  halving; of the others the sum over the rows they are run for, each time with the schemas read again. EXISTS ends its query after a row, a value
  after two (`sub::limited`). `WHERE id IN (SELECT ..)` then reads one row for each value.

## Cost

`cost::cost(statement, params, db)` is a bound on the work, in the `ensures` of `exec::execute_on` (`paid`). It is not a formula of the
table's size: `reach::scan_cost` follows the plan, so it counts the rows inside the bounds that the plan gets (`ways::plan`), for the outer
rows there are, up to the LIMIT. Four numbers:

- **reads**: calls of `get` and `seek`, and steps of a `Cursor`; each gives one entry at most and makes one search at most. A cursor reads ahead, so
  a scan makes far fewer searches than reads. **writes**: calls of `put` and `delete`.
  A read is an entry that comes back, not what the map passes over to find it. A map may have to pass over every deleted entry of the
  stretch that is searched, so a search made for each row must be of a narrow one. `Meter::asks` lists each stretch searched, with its end.
  For what INSERT and UPDATE do for each new row the list is in the `ensures` (`uniq::probed`, of `change::insert_rows` and of
  `exec::replace_rows`, which is all of an UPDATE after its scan): only `[p, cap(p))`, one entry, where `p` is an index's head and the columns
  of one of the new rows. A search without an end, or up to the end of the index, does not verify. Before, the check had no end, and an UPDATE
  that moves a UNIQUE column down passed over all the entries it had just deleted, for each row: 32 s for 8000 rows, now 0.4 s. For the
  stretches of scans there is no such clause up to the statement; `Cursor` ends where the plan's bounds end.
- **cmps**: comparisons of two rows (or keys) by sorting and grouping.
- **peak**: rows and keys in memory at one time, beyond those of the statement itself and, for a SELECT, its result.

With `k` indexes on the table, `h` rows that the condition picks, `lg(n)` the logarithm rounded up:

| statement | reads | writes | cmps | peak |
|---|---|---|---|---|
| CREATE TABLE | 1 | 1 | | |
| DROP TABLE of `n` rows | `n(1 + k) + 2` | `n(1 + k) + 1` | | 1 |
| CREATE INDEX, DROP INDEX | `2n + 2` | `n + 1` | | `n` |
| ALTER TABLE ADD COLUMN | `n + 2` | `n + 1` | | `n` |
| ALTER TABLE RENAME COLUMN | 1 | 1 | | |
| ALTER TABLE DROP COLUMN | `n + 2n(1 + k) + 3` | `2n(1 + k) + 2` | | `n + 1` |
| ALTER TABLE RENAME TO | 1 more | the same | | the same |
| CREATE UNIQUE INDEX | `3n + 3` | `n + 1` | `n lg(n) + n` | `n` |
| INSERT of `r` rows | `1 + r + 3rk` | `2r(1 + k)` | | `r` |
| INSERT .. SELECT of `r` rows | the SELECT, and as above | as above | the SELECT's | the SELECT's and `r` |
| .. ON CONFLICT, for each new row | `1 + 4k` | `2(1 + k)` | | 1 |
| .. ON CONFLICT DO NOTHING, for each row in the way, found by a scan `s` of the key | `1 + 4k + s` | `2(1 + k)` | the scan's | 1, and the scan's and 2 |
| .. DO UPDATE, for each row in the way | `2 + 11k + 2s` | `8(1 + k)` | the scans' | 3, and the scan's and 2 |
| scan of a table by the primary key, `w` rows in range | `w + 1` | | | 1 |
| the same by an index, `e` entries in range | `e + 1 + w` | | `w lg(w)` | `e + 1` |
| the same by `p` paths (IN, OR), which give `s` keys of `w` rows and read `e` entries for them | `e + p + w` | | those of each path, and `s (lg(s) + 1)` | `e + 2` |
| each SELECT of a UNION, `a` rows before it and `r` of its own | as a SELECT, and 1 for each table again | | its own, and without ALL `(a + r)(lg(a + r) + 1)` | its own and `a + r`; without ALL at least `2(a + r)` |
| ORDER BY and LIMIT of a UNION of `r` rows | | | `r lg(r)` | `3r` |
| `(SELECT ..)` in a statement, `v` values | as a SELECT | | and `v lg(v)` | and `v`, until the statement ends |
| the same with a column of the query around it, for `r` rows of that | the sum of `r` SELECTs | | their sum | the greatest, and `2r` |
| foreign keys, at the end of INSERT, UPDATE and DELETE: for each row put in | 1 for each foreign key of the table | | | |
| for each row taken out whose key did not come back | 1 for each table that refers to this one, once, and a scan of it for the rows with that key | | the scans' | the scan's |
| SELECT | 1 for each table, and the scans | | the scans' and the sorts' | the scans' and `2h`; `3h` if it groups, `4h` with a `(DISTINCT x)` |
| UPDATE that leaves the primary key and UNIQUE columns alone, `c` indexes having a column that SET names | `1 + scan + 2hc` | `h(1 + 2c)` | the scan's | the scan's and `2h` |
| any other UPDATE | `1 + scan + h + 5hk` | `4h(1 + k)` | the scan's | the scan's and `2h` |
| DELETE | `1 + scan + hk` | `h(1 + k)` | the scan's | the scan's and `2h` |
| UPDATE and DELETE with a subquery for each row | the SELECT of the rows in place of the scan | as above | the SELECT's | the SELECT's and `2h` |
| RETURNING, for `r` rows changed | | | | `r` more |

- **`e` is `w`** when the bounds take at most 232 bytes (`reach::lemma_reached`). Longer bounds are cut, and then the entries that agree with
  them up to the cut are read too.
- The reads with a `k` are one for each UNIQUE index and those of long entries, whose list is read before it is written.
- **Foreign keys** (`refs::refs_cost`): the scan of the referring table is by an index on the foreign key's columns if there is one, and then reads the
  rows found and 1 more. Without one it is the whole table for each row taken out, as in PostgreSQL and SQLite, which do not make that index either.
  A table without foreign keys that none refers to pays nothing.
- **`ON DELETE CASCADE`** (`toll::fall_cost`): each row that goes, its own or by CASCADE, pays for two searches in each table with a foreign key to
  its table (for the rows that go with it, then for one that must not need it) and for being written twice (taken out, and put back if the
  statement fails), and has at most two places in memory. A search is `toll::seek_cost`: with an index on the foreign key's columns it reads two
  entries for each row found and one more, without one the whole table.
- **A join** is nested loops: the scan of an inner table is paid once for each row that the tables before it give. With an index or
  primary key on the join column that is the matching rows and 1 more; without one it is the whole inner table each time, so two tables cost
  `n + n m`. That product is in the bound, not hidden: `cost::lemma_query_most` gives it as the most any plan reads. There is no hash or
  merge join.
- **A join in another order** (`cost::pass_cost`) costs what the nested loops cost in that order, a sort of the `h` rows found, and those rows held twice, the found and the kept.
  If a row fails, the join as written is paid too. Whether another order is taken depends on the statement and the schema only (`order::order_of`), so
  the bound of a statement is known before it runs.
- **From the first LEFT, RIGHT or FULL JOIN on** (`join.rs`) each step reads its table by one such scan for each row before it, by an index if ON allows one, and
  the rows so far and those the step makes are both in memory (`cost::steps_cost`); without one no product is ever held.
  `cost::lemma_mates_most`: a step over `n` rows and a table of `m` reads at most `n (2m + 1)`, and with an ON of `p` choices `n (pm + p + m)`.
  A RIGHT or FULL JOIN that joined `k` rows then reads the table once more, whole, compares `k (1 + lg m)` times, and holds `3 m` rows and marks more
  (`cost::alone_cost`).
- **A sort** is a merge sort, at most `n lg(n)` comparisons (`sort::sort_cost`), of the `h` rows that are left. GROUP BY sorts them, then
  compares neighbours (`n` more), each `COUNT`, `SUM` or `AVG(DISTINCT x)` sorts a copy of its column group by group (`agg::aggs_cost`: at most `n lg(n) + n` more), DISTINCT groups the result rows, then ORDER BY sorts the groups. ORDER BY does not use the order of an index, and with a LIMIT it still sorts
  all.
- The factor 2 of INSERT and 4 of UPDATE are for a statement that fails late and undoes its writes. ON CONFLICT keeps a note of what each row
  did, with the row before and after an update, to undo it: the peak is the sum over all rows (`cost::up_cost`).

How it is counted: `meter::Meter` wraps the map and counts the calls in ghost state that only it can change, so no loop can forget one;
`sort::Tally` does the same for comparisons. The rows
and keys in memory are counted by type: a list that grows with the data is a `pile::Pile`, each entry of a pile needs a place
(`meter::Room`), and only `Meter::take` makes places, which it adds to `held` and `peak`. A place is linear (a tracked value that is neither
`Copy` nor `Clone`, like `Budget` of the server's `byteq`): code that wants to hold one row more must have been given a place for it, or it
does not verify, and a place that is lost stays counted. What the types cannot see is a plain `Vec` of rows; `tests/memory.rs` finds those in the
sources, and lists the few there are with the reason (the result handed over, one batch of a cursor, the entries of one row).
Not counted: bytes, the pages below a call, evaluating expressions (LIKE takes the length of the text times that of the pattern), and binding names,
which is quadratic in the number of columns (at most 1000) and tables (at most 64) of a statement, never in rows.

## Not in it

The most used first:

1. **Correlated subqueries** in `IN`, in `ON`, over the rows of a GROUP BY, and in INSERT and RETURNING (`NoSuchColumn`, `NotGrouped`). `x IN (SELECT
   y ..)` can be written `EXISTS (SELECT * .. AND y = x)`. Also not one in a SELECT of a UNION that names a column of that SELECT; a UNION can itself be a
   correlated subquery.
2. **`INTERSECT` and `EXCEPT`**.
3. `ON DELETE SET NULL`, the actions of `ON UPDATE`, a foreign key to UNIQUE columns, `ALTER TABLE .. ADD FOREIGN KEY`, and names of
   constraints (`CONSTRAINT c`).
4. The other forms of `ALTER TABLE` (a column's type, its DEFAULT, constraints), `JOIN .. USING`, `NATURAL JOIN`.
5. Decimals, floating point, dates and other functions: there is no type for their results.

Limits: an expression tree of height 200, so about as many items in one IN list, 1000 columns, 64 tables in a FROM clause, 64 bytes in the
name of a table or index.
