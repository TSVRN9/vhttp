# The checked API (`dbkv::api::Database`)

`Db`'s methods have preconditions, which nobody checks for a caller that is not verified. `Database<D>` holds a `Db` under a type
invariant (`db.inv()`) and its methods have none: a call without meaning is refused with an `Error`, and the `ensures` say
exactly when and that nothing changed. A verified caller loses nothing: everything else is `TxnDb`'s contract on `db()`.

| error | from | cause, as proved |
|---|---|---|
| `Closed` | every call | exactly when the device failed before, or a call panicked (`closed()`); nothing changed |
| `NoTxn` | calls on `t` | exactly when the database is not closed and `t` is not open; nothing changed |
| `TooBig` | `put` | exactly when `!fits(k, v)`: over 511 bytes of key or 2^30 of value; nothing changed. A pair that fits can still be too much for the log at the commit |
| `Read`, `Corrupt` | `get`, `scan`, `seek` | nothing changed; the transaction goes on. Both name the page or table (`dbspec::seams::Place`) |
| `Full` | `begin` | nothing changed |
| `Conflict` | commits | a transaction that committed since `t` began wrote a key `t` read (`history::overtaken`); `t` left no trace |
| `Io` | `commit`, `commit_lazy`, `sync` | exactly when the database is closed from here on; `t` survives whole or not at all |
| `Read`, `Corrupt`, `Full`, `TooBig` | commits | the store refused; `t` left no trace. `Full`: no more pages are left than `t` can change (`TxnDb::crowded`); `TooBig`: it does not fit the log (`has_room`). Neither is ever said of a device that failed; the others only of one, or where there was no room |

`abort` also works after the device failed. `create_as` also takes how many flushes a commit does (`pager/interface.md`). `create` and `open` ask only that nobody else uses the device. `open` is
`db::open`: it checks the whole file, and gives the device back on failure, with the reason (`dbpager::refused::Refused`; `pager/interface.md`).

`open_own` is `db::open_known`, in a time that does not grow with the file. The caller vouches that `create` made the file and only this program changed it since; Rust does not check that.
What is noticed all the same, when a page or a table is read: a checksum that is wrong, and a version that is not the one its table says. Then the call says `Read` or `Corrupt`.

`check(from, n)` is one step of a scrub of an open database: it reads the next `n` pages in use from the device, not from memory, and the tables with their versions, and names each
that is unreadable or wrong (`dbspec::seams::Damage`). Begin with 0 and go on with `next`; between two steps anything else may be done. Proved: each page of the step is in the list or was found
as it was committed (`Pager::scrubbed`), and the list is empty on a device that does not fail. This holds for each step and the state it met; no theorem joins the steps of a scrub during which others commit.
Not read: the header, the tables of the tables, and the log. So the pages that the log still has, `logged` of them, are known to be right in memory only.
Not noticed: damage to what nobody reads, until somebody does; a file forged with good checksums. That old blocks are refused is tested (`db-stress --lies`), and proved only of single
ones (`disk/design.md`). `Sql::open` is this one, because it always asked for the same; `Sql::open_checked` reads every page first. `Database::open` asks for nothing, so it stays the one that checks.
`Database::theorem` is `db::theorem` without a precondition to check: any handle that is `whole()` has it.

Decisions:

- **A call takes the `Db` out of the handle and puts it back.** Verus allows no `&mut` to a field of a type with an invariant in a
  call that may unwind, and rightly: after a panic in a device the `Db` may be half changed. So the handle is empty meanwhile, and stays
  empty after a panic, which every later call reports as `Closed` (what `std`'s mutex calls poisoned). The `Db` is boxed, so
  this moves a pointer.
- **Its own `Error`**, not `DbError`, which has no `Closed` or `NoTxn` and is the seams'.
- **`put` checks sizes at once**, not at commit, where one entry would take the whole transaction with it.
- **Ids are `u64`**, as in `TxnDb`. They are never reused in one database; nothing stops a program from using one in another. The handles
  of `shared` rule that out.
- For `session.rs`: `take` and `of` are `pub(crate)`, so a session can run on a `Database` in the same way.
