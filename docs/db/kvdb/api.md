# The checked API (`dbkv::api::Database`)

`Db`'s methods have preconditions, which nobody checks for a caller that is not verified. `Database<L, P>` holds a `Db` under a type
invariant (`db.inv()`) and its methods have none: a call without meaning is refused with an `Error`, and the `ensures` say
exactly when and that nothing changed. A verified caller loses nothing: everything else is `TxnDb`'s contract on `db()`.

| error | from | cause, as proved |
|---|---|---|
| `Closed` | every call | exactly when the device failed before, or a call panicked (`closed()`); nothing changed |
| `NoTxn` | calls on `t` | exactly when the database is not closed and `t` is not open; nothing changed |
| `TooBig` | `put` | exactly when `!fits(k, v)`: over 511 bytes of key or 1018 of both; nothing changed |
| `Read`, `Corrupt` | `get`, `scan`, `seek` | nothing changed; the transaction goes on |
| `Full` | `begin` | nothing changed |
| `Conflict` | commits | a transaction that committed since `t` began wrote a key `t` read (`history::overtaken`); `t` left no trace |
| `Io` | `commit`, `commit_lazy`, `sync` | exactly when the database is closed from here on; `t` survives whole or not at all |
| `Read`, `Corrupt`, `Full`, `TooBig` | commits | the store refused; `t` left no trace. *Which* of them it is, is not proved: `Kv::apply` does not say |

`abort` also works after the device failed. `create` and `open` keep `db::create`'s and `db::open`'s preconditions on the devices, so these
two calls a plain program must get right itself (`TRUSTED.md`, "Files this database did not write"; task `open-any-file`). `open` gives
the devices back on failure.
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
