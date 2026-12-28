# The process could end itself with exit code 1 at any moment (C6)

**Defect.** `Turns::stop_failed`, the one call of `Sys::exit`, had no `requires`. `program` states the logs of the processes that return (`served`, `not_served`), and a call that never returns has no `ensures`,
so nothing was stated of a process that ends by it: a server that exits with code 1 after any turn met every statement. The comment of `not_served` said so ("left out, since no code runs after it to state it").

**Escape.** The statement of a run was looked for in `ensures` alone. For a fn of type `!` the statement has to be its `requires`, and nobody asked that of the one there is.

**Class.** C6 (a statement that a bad server meets): a call with an effect outside the process that asks for nothing. Of the calls that act on the world: `Rec`'s are tied by `start`'s `ensures`, which lists every
call; of `Turns`' the reads (`recvmsg`, `clock`, `getrandom`) say nothing to anyone; `refuse` and `stop_failed` ask now for the whole log; `sendmsg` and `wait` ask that the server be on course
(`crate::course`). What `cut_off` does not repeat of that is row wr-cut-off.

**Fix.** `Turns::stop_failed` writes the line and exits, and requires `host::cut_off` of the log with that line: start-up, turns' calls, then as the last call a `getrandom` that gave no 256 bytes and its fixed line, or no
turn at all, a build that `sized()` or `laid()` does not cover, and that line. The `sizes_ok` fns said only `r ==> sized()`, so a false answer proved nothing: each now ensures `r == sized()`.

**Catch.** The `requires`, at each call. `host::lemma_cut_off_rejects`: after a last call that is no failed draw, no line makes the log one of `cut_off`.

**Evidence.** Before the fix `t.stop_failed()` verified anywhere in `Host`; now `lemma_cut_off_rejects` proves its `requires` false there.
