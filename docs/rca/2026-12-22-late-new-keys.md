# A packet with newer keys and a lower number was accepted when it came second (RFC 9001 §6.4, 2026-12-22)

- **Defect**: §6.4: "An endpoint that successfully removes protection with old keys when newer keys were used for packets with
  lower packet numbers MUST treat this as a connection error of type KEY_UPDATE_ERROR." A peer that seals packet 20 in phase 0
  and packet 10 in phase 1 breaks the rule. If 10 comes first, 20 is not tried with the old keys. If 20 comes first, 10 opened
  with the next keys, the server updated, and no error was raised. The same held one phase on: a delayed packet opened with the
  previous keys raises the bar for the current ones, and one opened with the previous keys may be below one of the phase before.
- **Escape**: `rx_ordered`, the statement that was to say §6.4, compared packet `i` with a later packet `j` only where `j`'s number is
  the higher. The other order of arrival was no case of it, and its comment said the error "never arises". The matching
  statement for sent packets ranged over all pairs. A reviewer who had not written it found it by asking for a run.
- **Class**: C9's neighbour: a statement that holds because its premise leaves out the bad case. Here the premise was the order of
  arrival, which the RFC's sentence does not mention.
- **Fix**: the key phase keeps the highest number opened, the highest opened with keys before the current ones, and the highest with
  keys before the previous ones (`top`, `top_prev`, `top_older`). A packet that opens numbered below the one of the keys older
  than its own is KEY_UPDATE_ERROR (`kp_late`) and changes nothing. `rx_ordered` is over all pairs. No conforming peer meets
  it: the three are numbers of packets really opened (`top_of`), and its higher numbers have the same or newer keys.
- **Peers**: quinn-proto 0.11.9 (`packet_crypto.rs`) refuses an update whose number is not above every one received; ngtcp2 discards
  such a packet as if it failed to decrypt; quiche 0.24.0 accepts it.
- **Evidence**: `crates/quic/tests/key_phase.rs`, three runs; `lemma_kp_order_rejects`.
- **The class, looked for**: read, every "for all i < j" over a history in the QUIC and TLS statements of this area. `tx_ordered` and
  `conn_inv`'s packet numbers range over packets we send, whose order is ours; `kp_logged`'s are rising by construction. No other
  ranges over arrivals.
