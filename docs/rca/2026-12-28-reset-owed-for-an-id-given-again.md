# A Stateless Reset was asked for an ID that the client had retired and given again (C6)

**Defect.** `master::reset_seen` asked for the connection to end at a token whose ID `is_reset_to` found sent to and not retired. It counts both by the ID, over all the acts: after the client
retired an ID (number 1, say), and gave the same ID again as number 3, what we had sent to it as number 1 counted for number 3. quic marks the entry (`PeerCids::mark_sent`), so the server
passes such a token over until it sends with the ID again. The premise `assembly::resets_answered` asked `reset_seen` of exactly these datagrams, so it was false of our server there.

**Behaviour.** Lawful. The client broke a MUST (§5.1: "the same connection ID MUST NOT be issued more than once on the same connection"; §10.3.2 for a token), and §10.3.1 has "MUST NOT
check for any stateless reset tokens associated with connection IDs it has not used or for connection IDs that have been retired". To remember every ID ever sent with would also take
memory that the client sets the size of.

**Escape.** The excuse for a contradiction was stated where it was proved (`reset_out::token_alone`) and not in the clause itself, and the difference was left as a corner of a premise. No
check reads a premise against the server: nothing made anyone say whether the corner's datagrams were ones the server answers.

**Class.** C6 (a statement that our server does not meet, held up by a premise).

**Fix.** `master::is_new_reset_to`: the frame that gave the ID gave it anew, no earlier one nor the handshake had its number, ID or token beside something else. `reset_seen` asks of it alone.
The excuse is narrower than the one `all_resets_heard` had, which counted later frames too: a later contradiction of an ID in use ends the connection (`PeerCids::on_new_cid`), which quic now
says of its logs (`rfc_cids::frames_apart`, in `peer_tied`), so `told_alone` and with it `lemma_told_matches` hold of every ID given anew.

**Catch.** `resets_left::reset_corner` has no token disjunct: `lemma_reset_heard` proves `reset_seen` of every such datagram, so it is no premise. `critic::clauses::lemma_given_again_allowed`
says what is excused, `lemma_reset_ignored_rejects` and `critic::used::lemma_token_passed_over_rejects` refuse the new ID's token passed over.

**Statement.** `received_ok` (`reset_seen`).

**Evidence.** Before the fix `lemma_reset_heard` needed `token_alone` of every datagram outside the corner, which `token_at`'s contradiction made false of the history above while
`is_reset_to` held of it.
