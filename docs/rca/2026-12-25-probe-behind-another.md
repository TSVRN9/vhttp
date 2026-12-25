# A packet that was no probe took a probe's place (cl-actok, 2026-12-25)

- **Defect**: a PTO lets two datagrams past the congestion window (RFC 9002 §6.2.4). While a space owed a probe, another space that owed none could still send ack-eliciting data, if the window and the burst limit had room. That datagram
  is one of the two that RFC 9002 counts, so the space that owed its probe sent a third one past the window.
- **Escape**: quic counted probes by space (`probes_owed[k]`) and `rec_room_ok(k)` read only the count of space `k`. `recovery_life` says a packet beyond the window had a probe owed by its own space, which was true. The rule about the
  datagrams of all spaces together stands only in the master statement (`sent_allowed` with `probes`), and it was not yet proved of the server's lives.
- **Class**: C6: a limit over the whole connection kept as three counts, one a space, with nothing that ties them.
- **Fix**: `rec_room_ok` (quic conn/tx_collect.rs) and `v_rec_room_ok`: while any space owes a probe (`ld_run::probe_owed`), only a space that owes one sends more than ACKs. The probes go first; what waited goes in the next datagram.
- **Catch**: a proof. Recovery's history allows an ack-eliciting packet under a probe owed only if its own space owes one (`ld_run::sent_step`, `pto_step`), and `shell::fits_run::lemma_fits_end` carries it to the acts: of a client that stayed
  at one address, every datagram fits its window or is one of the two after a PTO (`master::recovery_proved`, used by `act_ok`).
- **Evidence**: `fits_run::lemma_owed_upto` (at every view recovery owes no more probes than the acts allow) rests on that conjunct: without it a packet of another space spends the acts' count and leaves the space's own. That is by argument; the old code was not run against the proof. Lives of several addresses: row mm-rec-paths.
