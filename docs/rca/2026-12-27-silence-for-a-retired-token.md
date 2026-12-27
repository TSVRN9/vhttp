# Silence excused for a reset token that the connection had given up (C6)

**Defect.** RFC 9000 §10.3.1: "An endpoint MUST NOT check for any stateless reset tokens associated with connection IDs it has not used or for connection IDs that have been
retired." `master::ends_in_given` let a datagram go unanswered, and begin no connection, when it ended in any token that the client of a connection that was over had given
(`token_given_by`): also the token of an ID that the server had retired, or never sent to. A server that kept such tokens and dropped a client's Initial for one met the statement.
Ours drops them from its table. The premise `given_answered` asked `received_ok`'s other clauses of the same datagrams, which was false of our server where the connection that was over
still held the token (it is silent, and lawfully).

**Escape.** Row e4-token-table narrowed the excuse for an open connection and left the over one to what was at hand in the proof: the frames received. What the server still holds once a
connection has ended was stated by no invariant (`quic::rfc_resets::tokens_held` is of open ones), so the wide form was the only one that could be proved.

**Class.** C6 (a statement that a bad server meets): an excuse drawn as wide as the proof, not as the RFC.

**Fix.** In quic, `rfc_tokens::tokens_given`, in `conn_inv` in every phase, has where each recorded token came from, that no frame acted on asked for more to be retired than the
connection has, and that nothing sent once it ended retired anything; `lemma_held_given` reads it for a token still looked for. `master::ends_in_given`'s second arm is
`held_to`: the ID was sent to and not retired before the end (`retired_by_end`; the frames of the last packet processed do not count, as they may stand behind the error that ended the
connection). `received_ok` excuses the same, so `given_answered` is no premise.

**Catch.** `critic::answers::lemma_retired_token_rejects`. For the class: an arm of an excuse names, in its doc comment, the RFC sentence for it, and a critic lemma refuses the nearest
case outside it (branch rule; skill theorem-clauses).

**Statement.** `received_ok`: the reset and version clauses and `client_met` are excused by `ends_in_given` alone.

**Evidence.** Before the fix `token_given_by` held of a retired ID's token, so `lemma_retired_token_rejects`'s history was `ends_in_given`.
