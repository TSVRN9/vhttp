# The client's parameters were not in before every ack-eliciting packet (C1)

**Defect.** `home_excepted` and docs/areas/cl-persist.md took it that the client's `max_ack_delay` cannot change under a pair judged: each ack-eliciting packet of a life left after the client's transport
parameters were in (`params_first`), since only a PING of a probe was in doubt, and "a pair needs an RTT sample before it, so the client's parameters were in before the loss". Both are false of a life that
is asked to retry. History: the client's ClientHello offers no P-256 key share; the server answers with a HelloRetryRequest in an Initial CRYPTO frame (RFC 8446 §4.1.4: ack-eliciting, so `params_first` is
false at once); TLS gives `PeerParams` only with its flight, on the second ClientHello. The client's ACK of that packet is an RTT sample taken before the parameters are in. The server is right: the RFC
demands the HelloRetryRequest. The premise is wrong. `quictls` test `curl_ch_two_datagrams_hrr` runs the history: an Initial with the HelloRetryRequest, no Handshake key.

**Escape.** The premise and the argument were prose beside a lemma that assumed them; no proof of the server's lives used either, and no witness ran the handshake with a retry against them.

**Class.** C1 (a document claims more than is proved).

**Fix.** No code of the server changed. The premise is now `mad_held`: the client's `max_ack_delay` was not raised after a pair was judged (`home_excepted::lemma_counted_upto`), which `params_first` implies and so does a
delay of at most 25 ms. Open (docs/areas/cl-persist.md): in such a life with a greater delay the server judges by another delay than RFC 9002 B.8.

**Catch.** `lemma_counted_upto`'s ensures names `mad_held`, so it cannot be dropped without a proof. A higher catch is that proof, which needs the server to judge by the delay held at declaration.

**Evidence.** The test above passes: the server's one packet carries the HelloRetryRequest and the only keys are Initial's.

**Since.** That proof is in: `2026-12-29-delay-at-the-pump.md`; `mad_held` and `params_first` are gone.
