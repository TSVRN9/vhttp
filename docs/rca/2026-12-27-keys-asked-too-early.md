# The keys of a packet were asked for as of its datagram (C6)

**Defect.** RFC 9001 §4.9.1: "a server MUST discard Initial keys when it first successfully processes a Handshake packet." `master::taken_ok` asks `!discarded` of the acts before the *datagram* (`a.take(seen)`). A datagram can
hold a Handshake packet and an Initial packet behind it, so a server that went on with Initial keys in such a datagram met the statement. Anyone who saw the client's first packet can make Initial packets. Ours drops the late one.

**Escape.** `seen` was put into the clause because the server opens a whole datagram with the keys it had when the datagram came, before it processes any of its packets. That is right of the keys that *opened* the packet. The clause was then
read as if it said too that the packet could be *processed*. MM-95 looked at a `seen` that was too early by a turn, not by a packet.

**Class.** C6: a clause that reads the state at another moment than the rule does.

**Fix.** `keys_gone`, of the acts before the packet itself, in `act_ok`'s arms for `Opened` and `Refused`. `live_rx::opened_live` proves it of `Opened` acts over the lives; `refused_when::refused_up` does so of the refused ones.

**Catch.** `critic::acts::lemma_initial_behind_handshake_rejects`. Of the clauses that read `a.take(seen)`, the others (`opened_ok`, `refused_ok`, `authentic`, `acked_before`'s) are about what opened the packet, and right.

**Statement.** `act_ok`: `keys_gone`.
