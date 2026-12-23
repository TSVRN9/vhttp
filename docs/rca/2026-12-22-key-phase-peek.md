# The key phase chose its keys by branches, and did not charge the look

Defect: `KeyPhase::open_1rtt` removed header protection once to read the Key Phase bit and the packet number (`peek`),
branched on both to choose the current, next or previous keys, then opened the packet, removing header protection again.

- The branches ran before the packet was authenticated, on two values header protection hides. RFC 9001 §6.3 forbids a
  timing signal that shows whether the Key Phase bit was invalid; §9.5 asks for the whole of the removal without one.
- The first removal's work (the mask, and a copy of the packet) was in no `tick`: `c_open_pkt` held `open_ct`'s work and
  the parse alone, about 36,300 units and one a byte too few for each 1-RTT packet.

Escape: `open_ct` had been made a CT root with everything it does; the key phase was written later around it, and its own
reads of the unmasked header had no root and no row but the open §6.3 one. `remove_hp` returns its work as a ghost value,
and `peek` dropped it (`let (u, _)`). The budget check reports `open_1rtt` as `none .. Unresolved`, so it did not see it.

Class: C7 for the timing (a MUST in an open row), and the cost sweep's (work returned as a ghost and dropped).

Fix: `quic::pkt_ct::select_ct`: the bit and the number choose under masks among all three keys, which are all read.
`open_sel_ct`, a CT root, chooses and opens, and gives the choice with an authentic packet only, so a branch on it before that
cannot be written outside the root. Its work is charged (`c_select_ct` in `c_open_pkt`); `x_open_datagram`, what the
callers pay, had the room and is unchanged.

Not covered: the binary (tr-42), and the second header protection removal itself, which is wasted work and not a signal.
After authentication the work does show a key update: `advance_sec` derives two secrets more than for another packet. §6.3
allows that ("An endpoint MAY generate new keys as part of packet processing", with the signal it names).

The others, read: quinn (`packet_crypto.rs`) and ngtcp2 (`ngtcp2_conn.c`) hold the next keys ready and branch on the bit
to choose; ngtcp2 still decrypts when no key fits, so that failure takes as long. quiche derives the next keys on the
bit alone, before the packet is authenticated, which is the signal §6.3 names. We hold them ready and do not branch.
