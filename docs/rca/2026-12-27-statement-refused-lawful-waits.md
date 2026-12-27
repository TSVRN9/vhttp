# The statement refused a lawful server that waited or was silent

**Defect.** `master::asleep_ok`, which `moves::lives_asleep` asks of every clock read, refused runs of our server that the RFCs allow, so the premise
was false of lawful runs (rows mm-held-up, mm-id-draw, mm-reset-late, mm-ended-owes).

| duty | what our server does, lawfully | what the statement accepts now |
|---|---|---|
| `Stream`, new bytes | waits for bytes on their way (RFC 9000 §13), or for a send queue: ten other streams have bytes in flight, or unsent for want of credit | `held_up` in `able`, no longer `kept_back` alone |
| `Streams`, a reset stream | keeps its request while ten streams are busy | `stream_over`: `all_busy`, beside `clogged` |
| `Reset`, a request answered before its error was known | lets the response finish (RFC 9114 §4.1) | `replied_first` in `owes_reset` |
| `Reset`, neither sent nor asked for by a STOP_SENDING nor a stream error | looks at the request only when no output waits | `stream_reset_due` or neither `clogged` nor `all_busy` |
| all, past the idle end or the handshake deadline | the connection is Closed in its slot (RFC 9000 §10.1) | `lapsed` in `debt` |
| all, a close it may make with no room to send it | is silent (RFC 9000 §10.2) | `lapsed`: `may_close` and not `may_answer` |
| `NewId`, a draw that repeated an ID | waits for the next datagram (RFC 9000 §5.1) | `id_draw_repeated` in `debt` |

**A second defect, of the first fix.** `held_up`'s `ten_busy` counted a stream as `rests::busy` did: also one whose bytes were never sent, whatever
kept them. So eleven written responses, each excused by the ten others, with window, credit and nothing in flight, could sleep for ever, which the
statement had refused before. The landing review found it. `busy` now counts unsent bytes only where the client's credit has no room for them
(`rests::unfunded`); quic proves it of the streams that hold its send queues (`h3s_new::lemma_holder_uncredited`); the critic is
`critic::held::lemma_unsent_answers_excuse_none_rejects`, with no premise about busy streams.
Escape: each critic of `able`'s excuses assumed the excuse away (`!ten_busy`), so none asked whether the excuse could be had for nothing.
Class: C12, the statement laxer than the RFC: an excuse that counts other things the server is excused for. Catch: an excuse in `able` gets a
`_rejects` critic whose premises are facts of the run only, not the negation of the excuse (skill theorem-clauses).

**Not a defect.** Row mm-echo-cap said that quic lets a fifth PATH_CHALLENGE's answer go. It drops the whole packet unacknowledged
(`Connection::gate_packet`, `gate_spec`), which `master::passed_over` accepts, so no packet the statement holds the server to loses an answer.

**Escape.** The clauses were written from the duty's side, and their critics show refusals only: nothing showed that the server's own waits are
accepted until a proof of "nothing is owed" reached that duty (`master::lifted`), and the premise over every clock read has no proof.

**Class.** C12 (semantics unfaithful): the statement stricter than the RFC.

**Catch.** `lifted` is a proof about the server's own waits (`resting::lemma_duties`, in `recovery_proved`): `Stream` and `Streams` are in it
without the exceptions they had, so an excuse missing from `able` for them fails the proof. For `Reset` beyond `lifted`, `NewId` and the ended
connection the catch is `moves::lives_asleep` itself, open (rows owes-lift, moves-lift): a further lawful silence would show only when it is proved.
