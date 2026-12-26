# After the client's close, any error let the server go on closing (C6)

**Defect.** `master::after_theirs`, as docs/rca/2026-12-26-close-behind-an-error.md had just made it, let a close go out again after the client's
CONNECTION_CLOSE whenever its code was an error's (`in_error`). It did not ask when the error came. A client closes cleanly in packet P1 and
breaks a rule in a later packet P2; a server that then sends PROTOCOL_VIOLATION twice met `accounts_proved`. RFC 9000 §10.2.2 lets it send one packet
and has it drain. Our server never did this (quic takes no packet after the client's close); the statement did not say so. Found by review.

**Escape.** The clause was loosened for one lawful history (an error with the client's close behind it, in one packet), and only the code of the close was
kept from it. The critics written with it were the old breaches: data after the close, a second close with NO_ERROR. Nobody wrote the breach nearest to the
lawful history, the same two frames the other way round. The proof knew more than the clause: `lawful_at` (quic rfc_conn.rs) has the frame that ended
the connection in front of the client's close, and the lift dropped that.

**Class.** C6 (a statement that a bad server meets): a reason named by its kind and not by its place.

**Fix.** `after_theirs` asks for `ours_first`: each close that goes out again has the code of a frame that ended the connection (`frame_closed`), that frame lies in the
packet with the client's first CONNECTION_CLOSE, and in front of it (`before_theirs`). An error behind the close, in a later packet, or in an earlier
packet that the server had passed over is no reason. `sent_allowed` and `theirs_last` both read it.

**Catch.** The clause is proved of the server's own lives (`theirs_last` in `accounts_proved`; `first_ended::lemma_broke_first`, theirs.rs). A code alone no longer meets
it, whatever error is found where. The other clauses that name a reason for a close were read for the same gap: `closes_known` judges the first close after the
client's too, and that one packet is lawful with any code that has a reason; `closes_first` places the frame already.

**Evidence.** `critic::theirs::lemma_reason_too_late_rejects`: the history above, four acts; it shows that P2 breaks the rule and that the old condition holds, and that
`accounts_proved` refuses it. `lemma_error_after_theirs_rejects`: any second close, whatever came and with whatever error, when the client's packet began with its CONNECTION_CLOSE.

**Left.** The clause is now narrower than the RFC for servers that work otherwise than ours: row mm-theirs-inline.
