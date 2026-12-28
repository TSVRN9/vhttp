# The statement asked for old keys on any packet number

**What.** `master::tries_gen` asked a server to try the 1-RTT keys of generation `g` also on a number above a packet that had come under the keys of `g + 1`. RFC 9001 §6.4: "Packets with higher packet numbers MUST be protected with either the same or newer packet protection keys than packets with lower packet numbers." So no client sends such a packet, and quic does not try those keys on it (`key_sel` tries the previous keys only below `first_rx`). The clause refused a lawful server.

**Why nobody saw it.** The clause spoke of generations and time only; `tries_gen` had no index of the datagram, so it could not say what had come before. The proof left the whole matter to a corner (`must_try` leaves out the generation), so nothing tested the clause against the code.

**Class.** A duty to read a packet that does not say which packets the sender may still lawfully send that way (theorem-clauses, "what no lawful peer sends"). Every other use of `tries_gen` goes through the same definition (`all_opened`, `errors_seen`), so one clause closes it.

**Fix.** `newer_came`, `came_numbered`: the keys before the next are asked for only on a number below every packet that came under the newer ones (equal numbers are never reused, RFC 9000 §12.3). Critics: `lemma_old_keys_above_newer_rejects` (the old rule), `lemma_delayed_old_keys_dropped_rejects` (the near case still refused).
