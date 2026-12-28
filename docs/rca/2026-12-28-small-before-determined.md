# `found_small` comes before our server can have determined it (C5)

**Defect** (caught on the branch; the clause is not in the merged statement). `master::sent_allowed` asked `found_small ==> spares_small` (RT4-4). `found_small` holds once a challenge of 1200 bytes is `waits_until` old: three PTOs of the current path or the challenged one, by the round trips when it was
sent. Our server gives a challenge up after three PTOs of the longest of all its paths, as they are when the timer looks (`quic::conn::pto_max`, `path::expired`). Between the two the path is not marked and data goes there.

History, by reading the code (no test was run): the handshake on address A with a round trip of 600 ms (PTO 1825 ms with 25 ms max_ack_delay). The client's address changes to B; it answers the small first challenge; the 1200-byte one,
sent at T, is lost, its path too small. The statement finds B small at T + 3072 ms (B's PTO is the initial 1024 ms), the server at T + 5475 ms. A request from B at T + 4 s is answered with STREAM frames on B: refused.
So `acts_allowed` is false of this life, and `master` says nothing of its run.

**Who is wrong.** The statement. RFC 9000 §14.2 binds an endpoint that "determines that the PMTU ... cannot support" 1200 bytes; we determine it when validation is given up, by a timer whose value §8.2.4 only RECOMMENDS. The same
difference of the two waits is row mm-path-backoff (there through `given_up` and a round trip that grows); here it needs no change of any round trip, and a client that goes on using B does not help (`too_small` has no such excuse).

**Escape.** The clause was added with "that our lives meet it is row rt4-small-path" and no history of our server on two paths was tried against it (theorem-clauses, "Say which state a clause reads").

**Class.** C5 (a statement that refuses a lawful server).

**Fix.** The clause is taken back. A later bound in `found_small` (the longest PTO, "may by the shortest, must by the longest") removes this history but not all: the server marks the path in a timer's unit, and a datagram's unit of the same connection
sends with no timer run before it (the timer of another slot is served first; or the ACK just taken shortened the PTO). A statement that is met needs the determination as an act of the server (as `Act::Path` for the fall back), with
a duty that the act comes by the longest wait. Row rt4-small-path.

**Proved toward it.** `Connection::expire_paths` and `fail_paths`: every path whose check for 1200 bytes is due when the timer runs is marked `mtu_failed`; `transmit` already puts only probes and closes, padded to 1200, on a marked path (P17).

**The statement since** (cl-rt4-smallstmt; not lifted to our lives yet). `Act::Small { to }` is the determination. It may come once three times the larger PTO is over, as it was or as it is; without it nothing but a close goes to the path
after the longest wait; and from it on only probes and closes do. The history above is accepted (`critic::small::lemma_small_by_shortest_wait_rejects`, named after the old rule). A second fault showed on the way: the client that answers from B after the
shortest wait kept `path_failed` false, so the statement had the connection stay on B when the server fell back to A. `path_failed` now holds from the act on (`lemma_small_path_stays_rejects`).

**What the lift needs of quic.** (1) Before a poll builds anything it marks each path whose check is due (Validated, not `mtu_ok`, `path::expired` at `now` by `pto_spec()`), and says which it marked, with `now` and that PTO, as the timer must for those it marks: `Act::Small` is written
there, before the `Act::Sent`. (2) What goes out on a path marked in the state after the marks is closes, or probes in 1200 bytes; P17 (`mtu_failed_frames`) says the length for a PATH_RESPONSE and not for a PATH_CHALLENGE. (3) The challenge out on a path that is Validated and not `mtu_ok` went in 1200 bytes (`challenge->0.2`): else
the mark is no determination by `small_ok`. (4) `mtu_ok` is set, and a mark taken back, only by a Handshake packet from there or the answer to a challenge sent in 1200 bytes; `on_response` takes the mark back for any answer. (5) `ask_moved` does not replace a check that is due and not marked.
**Of the shell.** The acts' round trips equal recovery's for a life with several addresses (now proved for one address only), a path evicted is `Act::Dropped` (row mm-dropped-act), and the woven lives (`strip::is_rec`) take the new act.
