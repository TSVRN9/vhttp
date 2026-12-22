# A verified fn with no cost contract on an entry path (2026-12-09, AEAD-COST)

- **Defect**: the shell's network-input, transmit and handshake entry points reached packet protection and key
  derivation through fns whose contracts said nothing about cost: crypto's AES-128 (`aes128_encrypt_block`), GCM
  (`aes128_gcm_seal_sel`, `aes128_gcm_open_sel`), HKDF (`hkdf_extract`, `hkdf_expand`); quic's header protection
  (`hp_mask`, `apply_hp`, `remove_hp`), the CT roots `seal_ct` and `open_ct`, `protect_datagram`, `open_datagram`;
  quictls's `initial_keys`, `packet_keys`; and quic's transport parameter codecs (`parse_transport_params`,
  `serialize_server_params`). Every one verified, every caller's cost clause held, and the work they did (about
  1300 loop iterations per protected byte, 36,289 per header protection mask, a sort of the unknown parameter IDs) was
  charged to no budget. `protect_datagram` also wrote into a growing `Vec` (amortized doubling, rule 7), and
  `parse_transport_params` sorted its unknown IDs at the end (`ids_have_dup`, O(n log n), not linear in its input).
  `h3s_rx::open_gen` stated `4 * x_conn(0)` and `h3s_glue::accept_conn` `2 * x_conn(d)`: neither named the opening.
- **Escape**: a Budget-taking fn's cost ensures is an upper bound on its own ticks. Work done by a callee that takes
  no Budget and returns no work is invisible to that bound: Verus proves the stated bound, which is true of the ticks
  and silent about the rest (the class sc-budget-unticked names). `tools/cost_charge.py` flags a `_b` fn that calls a
  cost fn whose budgeted twin exists, but these callees had no twin and no cost return, so there was nothing to
  flag; it also reads only a fixed list of quic files, none of them protect.rs, pkt_ct.rs, hp.rs, keys.rs or tp.rs.
  crypto had stated its work for the signature and key-exchange paths (SIGN-COST, KX-COST), so the gap looked closed
  from crypto's side while the AEAD and HKDF half was not.
- **Class**: C15 ALGORITHMIC COST, sub-class "verified callee with no cost contract on an entry path" (a cost bound
  that holds because the callee's work is not counted).
- **Fix** (AEAD-COST, rulings AEAD-R1..R5): every fn above states its work, as a `Ghost<nat>` return (crypto, quic's
  CT roots, tls's `hkdf_label_w`/`hkdf_expand_label_w`, quictls's `packet_keys_w`/`initial_keys_w`) or by taking the
  Budget (`open_datagram_b`, `protect_datagram_b`, `parse_transport_params_b`, `serialize_server_params_c`,
  `initial_keys_b`, `packet_keys_b`), linear in its bytes. `protect_datagram_b` writes into a `CapVec` reserved for
  `out_datagram_len(d) <= MAX_DATAGRAM`. `parse_transport_params_b` keeps the unknown IDs in a `byteq::avl` set,
  whose height is at most 31 for a 65535-octet extension, so its exported bound is `0x200 d + 0x400`. The callers on
  this base tick the work inside their existing terms: `open_gen` and `accept_conn` add `x_open_datagram(d) =
  0x4_0000 d + 1`, within `x_h3s_bytes` (`0x10_0000 (d + 1)` per call; per byte `0x4_0000` opening plus `0x8_0000`
  for the connection's two `x_conn(d)` against `0x10_0000`). The legacy chain (`pipeline::accept_datagram_b`,
  `receive_b`, `refeed_one_rtt_b`, `quictls::server::{accept_b, receive_b, refeed_b}`) names the opening in its
  bounds too.
- **Catch**:
  - now, mechanical: `cost_charge.py`'s twin rule applies to every fn above, because each has a budgeted twin (it
    found `accept_datagram_b` calling `open_first` during this task);
  - for the class, proposed (sc-budget-unticked's closing obligation, made a main-merge blocker here): ctmir's
    `cost_rel_mir` (CT-1..5) over every Budget-taking entry root, where a reached loop that is neither ticked nor
    counted in a callee's returned work is an unpaid cycle. The roots to register are the shell's entry calls'
    `_b` forms: `H3ServerG::receive`, `transmit`, `accept`, and `open_datagram_b`, `protect_datagram_b`,
    `parse_transport_params_b`, `serialize_server_params_c`, `initial_keys_b`, `packet_keys_b`. Until then the
    remaining uncosted callees on these paths are named in cat-C15-9b4 (the frame and header codecs) and
    sc-budget-unticked.

2026-12-22: `quic::tp_exec::TpParser`, fed byte by byte as the ClientHello arrives, replaced `parse_transport_params_b`, which is deleted.
