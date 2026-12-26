# A server that refuses a packet behind one that HTTP/3 objects to was refused (MM-173, cl-actok, 2026-12-26)

- **Defect**: `master::act_ok` let a packet be refused only where the life was not `ending` by all the acts before it. A datagram can hold two packets. The first resets the client's control stream, which HTTP/3 sees when it has read what the datagram brought; the
  second is one the transport refuses. By the acts the first had to end the connection already, so the clause refused the lawful server, ours too, that closes for the second. It also asked that no key was used up (`spent`), though that limits what is sent, not what is refused.
- **Escape**: the clause was written to stop a server that refuses again and again (MM-3), and was never derived for a life. `closes_timely` had the same case and was corrected (MM-155, docs/rca/2026-12-25-violation-behind-the-close.md); nobody looked for the other clauses that judge between two packets of a datagram.
- **Class**: C12: a clause that refuses a lawful server. Every clause that asks `ending` was looked at: the others ask it of a datagram sent or of a wait, and both come after the whole datagram was read.
- **Fix**: `master::still_up`: no close of ours and no packet refused before, and nothing had ended the connection when the datagram of the packet was taken up.
- **Catch**: a proof: `refused_when::lemma_refused_up` derives it for every packet refused in every life. It needed one fact more of quictls: a connection refuses one packet at most (`refused_said`).
- **Evidence**: `refused_when::lemma_refused_up` (our own server is accepted), `critic::clauses::lemma_second_refused_rejects`, `lemma_over_refused_rejects` (what the clause is there to refuse still is).
