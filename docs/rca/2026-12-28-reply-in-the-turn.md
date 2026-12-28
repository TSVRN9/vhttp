# A response in the turn that read the request's error (C12)

**Defect.** `master::act_ok` refused a `Reply` only if an earlier clock read had shown a stream error in the request's bytes (`error_known`), and `replied_first`, which lets such a
response finish without a RESET_STREAM, counted the same way. A server that read the error could answer the request as a good one later in the same turn, and then owed no reset
(RFC 9114 §4.1.2). Found by reading; our server does not do it.

**Escape.** The fix of MM-193 took the clock read as the mark of "read before answered", because no act orders two things of one turn. But the order was known: a unit's reads come before
its replies (`exact::said_acts`). The critic lemma written then (`lemma_error_of_the_turn_rejects`) recorded the laxness as needed, without asking which server needs it.

**Class.** C12: the statement laxer than the RFC, an exception taken for a whole span of time where only one order in it is lawful.

**Fix.** `master::may_reply` asks `unspoilt` of the bytes read before the `Reply` too: no stream error, or a head HTTP/3 answers itself (`rfc_own_status`: CONNECT, a foreign scheme),
since it drops the bytes behind that head unread and may have answered before they came (RFC 9114 §4.1: "A server can send a complete response prior to the client sending an entire
request if the response does not depend on any portion of the request that has not been sent and received"). `replies_owed` (proved) asks `unspoilt` of each response.
The proof that our server meets it: a response of the application's goes to a request held, a held request can still be answered, and h3 takes no response to a stream in error
(`quic::h3s_cuts::lemma_held_whole`); h3's own answers are those of `rfc_own_status` (`quictls::talked::lemma_whole_step`). For this `h3s_ensures_send_response` now says too that a
response reads nothing more.

**Catch.** `critic::refusals::lemma_reply_in_the_turn_rejects`, `lemma_malformed_get_in_the_turn_rejects` (a GET whose HEADERS frame comes twice). For the class: the skill theorem-clauses
asks, of a clause that counts from a clock read, what the acts between two clock reads already order.

**Statement.** `act_ok`'s `Reply` arm and `replied_first` are stricter; `says_owed`'s `Reply` arm has `unspoilt` more.
