# cl-resent2: row mm-quits-settled, the second half (premise `acts_allowed`)

Takes over cl-resent (its note and patch: docs/areas/cl-resent.md), with cl-quits and cl-close-resets merged.

## Done: the token excuse of a silent end

`shut_ticks::went_silent` had `master::token_came`: any datagram before the clock read that ended in a token of the client's. It has
`shut_ticks::token_ended` now: the acts have no `Reset`, and nothing of an open connection comes after that datagram (`none_after`). A clock
read is judged by why the connection ended (`shut_why::lemma_gone_why`, by recursion on the views), and every other ground is proved.
`master` is unchanged; the premise asks less.

## Left of the clock reads

1. One datagram: a packet of it has the server close (CONNECTION_CLOSE owed, none sent), and its last 16 bytes are the client's token. The
   server does right (RFC 9000 §10.3.1 MUST). `exact::reset_now` asks `quictls::resets::quiet`, so the life has no `Reset`. To put one there,
   `reset_told` is needed of the connection after the datagram, and `rfc_resets::lemma_reset_told` needs `q_tied`, kept only of an open
   connection. Following the token from the state before the datagram is not enough: `reset_by` asks `s >= told_prior` of all frames
   received, which the datagram's own packets add to.
2. `told_retire` and packet numbers used up (docs/areas/cl-quits.md, cl-resent.md).

## Left: an `Opened` behind the packet that ended the connection (`quits_told::shut_in`)

The unit of a datagram that ends its connection is added by `woven::whole_one` with no step of recovery, so what an ACK frame of an earlier
packet of that datagram decided is not done in the acts. Weaving it as `end_ld` does for a transmit needs the history of loss recovery up
to the ending packet, and every fact of it from quic up is stated of a connection open after the call (`quictls::qsg::went::heard_on`,
`conn_ran`). Not started.
