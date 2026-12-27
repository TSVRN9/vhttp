# The first packet that opened stood in for the datagram's first (C6)

**Defect.** RFC 9000 §12.2: "Receivers SHOULD ignore any subsequent packets with a different Destination Connection ID than the first packet in the datagram." The connection compared with `packets[0]`, the first packet that
the walk had opened (`rfcq::first_dcid`). When the datagram's first packet did not open (its keys not there or gone, or a forged one), a packet to another of the connection's IDs behind it was processed, an error in it closed the
connection, and a good packet to the first packet's ID behind that one was dropped. Only a client that breaks §12.2 ("Senders MUST NOT coalesce"), or someone on the path who puts datagrams together, sends such a one.

**Escape.** Known since phase-cl-processed (row gate-walk-ends, (2)) and left as a SHOULD. The statement over the history had the server's own reading as an excuse (`whys::mixed`: a packet to another ID *opened* in front), so it was met.
It was found when the clause was compared with the master's (`all_opened` asks for each packet to the ID of the datagram's first header, `addressed`): the two do not agree, and the proof of the one from the other had to leave a corner.

**Class.** C6 (a statement in the code's words): the excuse named what the code compares with, not what the RFC does. The other comparisons with "the first" were looked at: the pass over the datagram that completed the handshake
takes the first header's (`h3s_rx::all_to_spec`), the original ID of a new connection is the first header's (`accept`), and so is the lookup in the route table. None other reads `packets[0]` for the datagram.

**Fix.** The walk over the datagram compares: `protect::walk_own` drops a packet, or an error, whose ID is not the first header's (`walk_own::first_id`, `to_first`). What the connection then finds as `packets[0]` has the first header's ID,
so its own comparison never refuses anything and stays as it was. The failure count and the key phase go on as before: a packet to another ID that fails still counts for the limit of RFC 9001 §6.6.

**What it changes besides.** A client's first datagram with an Initial in error in front and a good one to another ID behind it now begins the connection of the first, which closes; before it made none.

**Catch.** `opened::walk_whole` and `walk_order::none_missed` say that what is not handed over is `passed_by`, by the first header alone. `excused` has `to_another(d, dcid)` in place of `mixed`, and `packets_left::corner_at` lost
the arm: a server that compares with the first that opened no longer verifies. `critic::met::lemma_unexplained_packet_rejects` refuses a server that is silent about a packet to the first header's ID, whatever opened in front of it.

**Evidence.** crates/quic/tests/pipeline.rs `other_dcid_behind_an_unopened_first_ignored`; rows gate-first-id and gate-walk-ends.
