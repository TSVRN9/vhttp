# Area: a secret freed unwiped on an error path (phase-cl-wipeerr)

The bug class of docs/rca/2026-12-23-key-file-on-refusal.md, closed by contracts: crypto, tls, quictls, quic, loader, shell.

## The form

**The owner makes the buffer and hands it on; who can fail holds only a `&mut`, and ensures it zeroed in every outcome.**

- An owner makes the buffer empty, or takes it from a maker that cannot fail, and as its next act calls one worker with `&mut`.
- The worker may return where it likes. Its `ensures` say `wiped(final(buf)@)`, or, where the length matters, `== zeroed(n)`, with
  no condition on the result. A new early return that forgets the wipe breaks that line.
- Who only needs to look borrows: `tls::config::build_config` reads the chains by `&`, and `ServerConfig::new`, which cannot fail,
  takes them. What must come back by value is zeroed by contract:
  `loader::load::pkcs8::fill_or_forget` (refused: d is zeroed).
- Five types wipe themselves in a verified `Drop`, which covers every path: `tls::flight::Traffic`, `quictls::glue::Rand`,
  `quic::key_phase::KeyPhase`, `quic::cid::LocalCids`, `quic::stateless::ResetKey`.

Why not a `Drop` everywhere: Verus wants `opens_invariants none` of a `drop`, which vstd does not give for a `Vec`'s methods (tr-43),
and `Drop` hides from the contract who holds the bytes. The C
and Rust stacks leave it to a destructor or to a call by hand (BoringSSL's `OPENSSL_cleanse`, rustls's `zeroize`; from memory, not
read for this change); a destructor covers every path, a call by hand has nothing that checks one was not missed.

## Every fn that owns a secret and can return early

| fn | secret | what proves the wipe on each path |
|---|---|---|
| shell::host::program, serve_keyed, start, read_key, read_file, read_chunks | the key file, and the read's array | `program` owns it; `wiped(final(key)@)` of each worker, for `start` and the reads on each `Err` |
| shell::server::Server::boot | route, Retry and reset keys | `boot` owns them; `boot_keys` fills them and cannot fail; `boot_units` ensures the three zeroed |
| loader::load::load, load_back, load_end | PEM blocks, key and certificate DER (`Held`), the signing key | `held_wiped` always, `chains_wiped` on `Err` |
| loader::load::keyfile_x, pem, pem_in, b64 | PEM text, blocks | `held_wiped`, `blocks_wiped`, `wiped(final(text)@)`, `zeroed(b64_held(..))` on a refusal |
| loader::load::pkcs8::pkcs8 | the parsed key | `fill_or_forget` is the one step that can fail with it |
| loader::load::key_x, key_rsa, key_rsa_in, rsa_make, rsa_judged, key_p256 | RSA d, p, q, the primality certificate, P-256 d | each part `== zeroed(old length)` in every outcome; `cert_forgotten` |
| tls::config::build_config | the chains' keys | it borrows them; the caller keeps them (`load_end` zeroes them on a refusal, `load_own` hands them to `ServerConfig::new`) |
| tls::flight_s::build_flight_s_b, flight_z_b, flight_kx_b, kx_b | ECDHE scalar and shared secret | `kx_b`: d zeroed always, z written only on `Ok`; `flight_z_b`: z zeroed always |
| tls::flight_s::flight_rest_b, flight_signed_b, flight_events_b | handshake and 1-RTT secrets | `flight_signed_b`: the three and z zeroed; `flight_events_b`: both 1-RTT copies |
| crypto::gcm::aes128_gcm_open, crypto::gcm_sel::aes128_gcm_open_sel | the AES key schedule | `open_in`, `open_sel_in`: `final(rk)@ == zeroed(176)` |
| crypto::p256::p256_ecdh | the shared point | `ecdh_out`: both coordinates zero |
| crypto::ecdsa::p256_ecdsa_sign | the scalar's copy, K and V, the nonce | `sign_in`: x, K, V zeroed; `attempt`: the nonce zeroed |
| quic::pkt_ct::open_sel_ct | the selected packet keys | `open_wiped`: all three zeroed |
| quictls::qsg::accept::accept, accept_keyed | the Initial keys (RFC 9001 §5.2: from a public value) | `accept` owns them; `accept_keyed` ensures `pair_zeroed(final(keys)@[0])` in every outcome |

## Owners that cannot return with the secret in hand

No branch leaves these between the making and the wipe; an assert (or the wipe's own `ensures`) says it is zero. A return
added there is not caught (the RCA says so).

- crypto: `aes128_encrypt_block_work`, `aes128_gcm_seal`, `aes128_gcm_seal_sel`, `gcm_tag_exec`, `ecdsa_s_exec`, `rfc6979_init_exec`,
  `rfc6979_next`, `sign_in`'s next K and V, `attempt`'s limbs, `hkdf_expand_work` (its one early return is before any secret is made),
  `hmac_sha256_core`, `scalar_or_one`, `scalar_in_range`, `rsasp1`, `compress`, `sha256_cat`.
- tls: `flight_tail_b`, `hkdf_expand_label_32_w`, `label_1`, `handshake_secrets`, `master_secret`, `verify_data`.
- quictls: `expand_16`, `expand_12`, `initial_keys_w`, `on_secrets`, `install_1rtt` (its early return is before the keys are derived),
  `tls_failed`, `sync_keys`, `forget_pair`, `forget_sec`, `next_pair`, `advance_sec`, `initiate_kp`, `drop_empty`, `refeed_rx`, `rx_pipe`.
- quic: `KeyPhase::retire`, `note_validated` and `abandon_at` (reset tokens: the peer has them).
- crypto and loader, from cl-wipes: `limbs_to_be_n`; `load::big::{add, mul, drop_wiped}`, `fixw::{mul_w, pow_w}`,
  `pratt::{modpow_is_one, factor_cheap_x, prod_eq, lucas_one, check_node}`, `rsakey::{congruent, rsa_arith_ok}`. A buffer one of
  them returns is its caller's to wipe.
- shell, from cl-wipes: `drop_slot`.
- shell: `boot_keys`, `Server::turn`, `part_work`, `serve_again`, `timer_unit` (its early return is before the draw), `draw_open`,
  `draw_secret`.

## State

Done: all of the first table (`accept` by cl-wipes). Not reached: see the RCA. What the
review of this work found, and what became of it: docs/areas/cl-wipeerr2.md.

Checked: `prepush.sh -k` over byteq, crypto, loader, tls, quic and shell exits 0 (gates, tests, ct-check, five seeds, highest 6.87M:
quic's `poll_frames_b`, untouched here). `ct-binary.sh` was red on the machine that built it, in lines the unchanged base has red there too.
