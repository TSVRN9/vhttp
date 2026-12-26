# `.schema` and `--adopt` refused every database with a CHECK or a foreign key

**Found** by phase-cl-db-finish, 2026-12-26, reading `db/cli/src/adopt.rs` against `layout::schema_row`. No test had failed.

**What.** The row in which a table's schema is stored got new parts at its end: CHECKs, foreign keys, and the tables that refer to this one. The verified engine reads them with proved decoders.
`db_cli::adopt` has a reader of its own, since it must read files that nobody vouches for, and that took each part for an index and gave up at the first that was none. So `dbsh --adopt` said of
a file that this program had made that "it holds something that no table has", and `.schema` failed on it. Nothing wrong was taken: `Sql::adopt` compares, and a reader that is wrong makes it refuse.

**Why it was not seen.** Two branches: one made `--adopt`, the other the constraints, and the join of the two was textually clean. The tests of `adopt` had tables from before, and the random tables of
`db_cli::random` have no constraints. The second reader is not verified, so no proof tied it to the layout.

**Fix.** It reads all parts and writes them as SQL again, CHECKs too. Tables are made in an order in which they can have been made (parents first, and the children of one parent as it lists them), and rows
that refer to rows of their own table go in after those that they name, those in a circle in one statement.

**The class: a second reader of a format, outside of the proofs, that a new part of the format does not reach** (C9). `db/cli/tests/adopt.rs::all_is_there` takes the schema and the expression apart without `..`
or `_`, so that a new field, form or function does not compile until somebody has been at the test whose tables have each of them; an operator is a `match` in `adopt::op`. That test makes a database with every
part, has it adopted, and makes the same database again from the text of `.schema`. It is the only second reader: `grep -rn 'split_first_chunk::<8>' db/` finds no other for stored values.
What this cannot see: a new part of the row that is no field of `Schema`.
