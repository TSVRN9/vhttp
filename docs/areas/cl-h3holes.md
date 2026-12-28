# cl-h3holes: two holes found by reading at 47b03bd89

1. **A reset in place of the owed answer** (RFC 9110 §5.4, RFC 9114 §4.1.1). Closed in the statement and in the run clause: docs/rca/2026-12-28-owed-answer-reset.md.
2. **A response to a request already in stream error, in one turn** (RFC 9114 §4.1.2). Taken by cl-replyturn (branch phase-cl-replyturn, row mm-reply-same-turn); not touched here.

Open: row h3holes-rejected-unwritten. What a proof needs: an invariant of the glue beside `quic::h3s_why::h3s_why`, that a stream we reset with H3_REQUEST_REJECTED and no GOAWAY
excluded has `v_emitted` empty. HTTP/3 rejects only a request whose head it has not handed on (`h3s_ans::ans_one` has `send_open && !resp_open ==> em.len() == 0`; a trailer
section over the limit is a stream error, `rfc_too_large`), so the behaviour holds; every step that writes must be shown to write on no such stream.
The client's own STOP_SENDING(H3_REQUEST_REJECTED) echoed on an answered request is row rt4-rejected-echo, not touched here.

Handover at daf2c5401: seed 0 of quic/h3s_whyrun, quictls/qsg::reads, shell/{master::sent, reads, critic::clauses}; cargo test of quic, quictls, shell; the cheap gates. Not run: whole crates, seeds 1-4.

Stopped at the usage limit. Done and Ready (daf2c5401): hole 1. WIP, not landed: rows h3holes-rejected-unwritten and rt4-rejected-echo (cl-h3holes-unwritten.md, cl-h3holes-echo.md). Hole 2 is phase-cl-replyturn's (Ready: 06c117c28). Next: land the echo patch, then the unwritten one.
