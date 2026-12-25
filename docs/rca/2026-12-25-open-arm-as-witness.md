# Two open arms made a clause about masked closes say nothing (cl-closes, 2026-12-25)

- **Defect**: `master::app_known` (D1) names what is not proved of HTTP/3's closes as arms of a disjunction. In 06ff43d62 the arms for H3_GENERAL_PROTOCOL_ERROR and H3_NO_ERROR had no condition. `close_known` says of an
  APPLICATION_ERROR below 1-RTT that some code `y` of `app_known` stands behind it: `y = H3_NO_ERROR` always did. So that clause held of any server, and the premise of its critic lemma, that no `y` is known, could not be met.
  Nothing false was proved, and the server did what it should; the statement was empty in that place.
- **Escape**: the critic lemma `lemma_masked_groundless_rejects` verifies with a premise nobody can meet, and nothing asks for a history that meets it. The arms were judged one by one under a fixed code, where they are honest; under an
  `exists` over the code each is a free witness.
- **Class**: C6, a statement that leaves room: an open arm without a condition, below a quantifier over what the arm fixes.
- **Status**: found and fixed in a working copy; the fix is not on the branch yet (row mm-close-app).
- **Fix**: each arm has the part that can be proved. H3_NO_ERROR: the server was asked to stop before the life's last clock read (`stop_ticked`). H3_GENERAL_PROTOCOL_ERROR: the client's transport parameters and MAX_STREAMS frames allow
  fewer than three streams (`few_uni`, `log_few`). H3_CLOSED_CRITICAL_STREAM had its STOP_SENDING from the start.
- **Catch**: `critic/closes.rs`: `lemma_app_groundless_rejects` refuses each code without its condition, the two included.
- **Evidence**: that lemma, and `shell::closed_h3::lemma_app_judged`, which proves the conditions of the server's lives.
