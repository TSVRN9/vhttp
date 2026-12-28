# A reason to stop reading taken as a reason to give up the answer (C12)

**Defect.** `master::frame_ok` took for a RESET_STREAM every reason `rfc_h3_abort` has, the one rule for both directions of a request stream. Its second reason (a head HTTP/3 answers
itself: CONNECT, a foreign scheme, a header section over our limit) allows H3_NO_ERROR and H3_REQUEST_REJECTED whatever was written and whatever the client's SETTINGS say. So the
statement took a server that reset the stream in place of the 431, 421 or 501 it owes (RFC 9110 §5.4, RFC 9114 §4.1.1), or cut a written answer with "not processed". The run clause
`resets_reasoned` (`quic::h3s_whyrun::reset_reason`) was as lax. Found by reading; the server does neither (HTTP/3 writes the answer or, the client's limit having no room for it,
rejects).

**Escape.** `quic::h3s_why::reset_why`, the glue's invariant, already refused H3_NO_ERROR and asked for the tight limit, but the run clause and the master were written from
`rfc_h3_abort` and dropped both. The groundless-reset critic (`lemma_reset_groundless_rejects`) begins "not `rfc_h3_abort`", so it could not see what that predicate lets through.

**Class.** C12: the statement laxer than the RFC, one predicate shared by two acts of which only one has all its reasons.

**Fix.** `master::cuts_answer`: beside `rfc_h3_abort`, a reset needs the request's stream error, or H3_REQUEST_REJECTED for a request a GOAWAY excluded, or for one with no
response written and `over_their_limit`. STOP_SENDING is unchanged. `reset_reason` refuses H3_NO_ERROR, and H3_REQUEST_REJECTED unless the limit is tight or a GOAWAY excluded the
request; `lemma_run_why` (proved) gets both from `reset_why`. That no rejected stream held bytes of a response is not in the run clause: row h3holes-rejected-unwritten.

**Catch.** `critic::clauses::lemma_owed_answer_reset_rejects`, `lemma_answer_rejected_rejects`, the near case `lemma_rejected_with_no_room_rejects`; `quic::h3s_whyrun::lemma_reset_reason_rejects`.
For the class: a critic of a clause asks it of each reason of a predicate the clause borrows, not only of "no reason".

**Statement.** `frame_ok`'s ResetStream arm and `resets_reasoned` are stricter.
