# The client's STOP_SENDING code said our request was not processed (C6)

**Defect.** RFC 9114 §4.1.1: "Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests that were partially or fully processed." `quic::send_stream::SendStream::on_stop_sending` copied the client's STOP_SENDING code into
RESET_STREAM, as RFC 9000 §3.5 suggests, so a STOP_SENDING(H3_REQUEST_REJECTED) for an answered request came back as a reset that tells the client to send it again.

**Escape.** QUIC's copy rule was specified and proved as it stands, and `master::frame_ok` took any code a STOP_SENDING had named. Nobody read the application protocol's limits on a code against the transport's copy of one.

**Class.** C6 (a statement that a bad server meets): two RFCs meet on one field, and only the one that allows was asked.

**Fix.** `send_stream::echo_code`: H3_REQUEST_REJECTED is answered with H3_REQUEST_CANCELLED (§3.5 lets the code differ), every other code is copied. `frame_ok` takes the same, and refuses H3_REQUEST_REJECTED for a replied stream.

**Catch.** `critic::asked::lemma_rejected_after_reply_rejects` (and `lemma_rejected_stop_cancelled`, the near case accepted). For the class: a value the server copies from the peer into its own frame must be read against every MUST NOT
on that field, of the layer above too.

**Statement.** `master::sent::frame_ok`, ResetStream. It is part of `sent_allowed`, under the premise `acts_allowed` (docs/master-theorem.md). `accounts_proved`'s `resets_unreplied`, proved of the server's own lives: a stream ever reset with H3_REQUEST_REJECTED has no reply,
before the reset or after it.

**Evidence.** `lemma_rejected_after_reply` verified before the change (the statement accepted the reset).
