# The DF request was proved of `boot` and missing from the statement (RT4-1)

**What.** `master` accepted a history with no `DfRequested { ok: true }`: a server that serves with datagrams the kernel may fragment (RFC 9000 §14, MUST NOT).

**Root cause.** `boot` ensures the history's first three events, and row dq-df was closed on that `ensures`. `master` is what the server guarantees of a history, and nobody asked
whether it says what `boot` says. A property proved of one entry point is not thereby in the statement.

**Fix.** `master::df_asked`, a conjunct of `master`, kept with `key_drawn` from `boot` through every turn.

**Class.** An `ensures` of an entry point about the history that no clause of `master` repeats. Of `boot`'s: `Start` is `begins_with`, the draw is `key_drawn`, the request is now `df_asked`.
`critic::asked::lemma_fragmenting_rejects` fails if the conjunct goes.
