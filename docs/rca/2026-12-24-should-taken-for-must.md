# The statement made three SHOULDs, or less, end the connection (cl-tlsens3, 2026-12-24)

- **Defect** (MM-133): `master::must_close` was "some code of `broken` fits", and `broken` lists every violation that a close may name. So `ending` asked a server to stop after a changed final size (RFC 9000 §4.5:
  "Generating these errors is not mandatory"), after an acknowledgment of a packet not sent (§13.1, SHOULD), and after STOP_SENDING or MAX_STREAM_DATA for a stream of ours that nothing went out on, which the server may
  have created (§19.5, §19.10). Ours goes on in the first case, for a stream it has forgotten, and in the last.
- **Escape**: `life_ok` is an open conjunct, so nothing compared `must_close` with what the server ends for (`frame_must`, quic). Lifting D2 did.
- **Class**: one definition used for two questions: which code fits, and whether the connection has to end.
- **Fix**: `must_end` with `act_ends`: `frame_broken` but for `may_pass`, which has those three and the credit counted past a final size that was broken. `broken` still gives the codes of a close.
- **Catch**: the proof of `errors_end` for every life compares the whole list with quic's (`frame_ends.rs`, `lemma_none_ends`): a SHOULD among the MUSTs breaks it. That a MUST still ends the connection:
  `critic/closes.rs`, `lemma_past_credit_rejects`.
- **Narrowed in review**: the first `may_pass` excused STOP_SENDING and MAX_STREAM_DATA for every server-initiated ID, also one that no server of ours opens (past `MAX_OWN_UNI`), and after one broken final size every flow control
  error on every stream. §19.5, §19.10 and §4.1 are MUSTs there, and quic keeps them. Now only the streams that may be ours, and only the connection's credit: `lemma_stop_of_no_stream_rejects`, and
  `lemma_past_credit_rejects` without its premise on the other streams.
- **Evidence**: those lemmas.
