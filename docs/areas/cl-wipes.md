# Area: the wipe rows cl-wipeerr2 left (phase-cl-wipes)

## What was decided

- **A packet key is neither `Copy` nor `Clone`** (`quic::aead::{PacketKeys, KeyPair}`). A copy is a call of `copied`, so `grep copied`
  lists them: `KeyPhase::rotate` and `h3s_kp::open_accept` (quic), `place_keys`, `install_1rtt`, `on_secrets`' pair and `accept`'s
  hand-over to `start_tls` (quictls).
- **The lower layers' `drop_empty` borrows** (`&self`; `&mut self` for `QuicServerApi` and `QuicServerG`, which zero their keys and
  secrets where they lie and ensure `qs_forgotten`). The owner keeps the value and decides where it is dropped.
- **A dropped connection is wiped in its slot.** `shell::units_g::drop_slot` forgets the keys, writes the connection into the slot
  and then `None`: the old value is dropped where it lies, so `KeyPhase`'s and `LocalCids`'s `Drop`s zero slot memory. A `Box` per
  connection would have needed new allocation accounting. Its `ensures` now says `slots@ ==` where it said `slots ==`: a `Vec` that
  was written twice has the old elements, and Verus does not call it the same value.
- **The loader's integers are wiped by the worker that makes them** (the form of docs/areas/cl-wipeerr.md). `big::mul` and `big::lt`
  work in place, with no shifted or padded copy to forget; `big::drop_wiped` zeroes what is left, through `byteq` (a wipe in the
  same crate as the drop is deleted by rustc).
- **A secret type with a verified `Drop` is possible but not done** (row sc-wipe-owners).

## A whole connection

crates/quictls/tests/e2e_g.rs `a_connection_frees_no_secret`: over a handshake and the drop of the connection, no heap block the
server frees holds a traffic secret, a packet key or a header protection key. One IV did turn up, as stale stack octets in a freed
frame list (debug test build only): row sc-wipe-padding.

## Cost

The wipes are counted: the exact cost specs of `load::big`, `fixw`, `pratt`, `rsakey`, `limbs_to_be_n` and `rsasp1` grew by the
octets zeroed. No closed-form bound above them changed.

## Checked by running

crates/loader/tests/freed.rs, debug and release: no block freed during a start or a refusal holds 16 octets of P-256 d or of RSA
d, p or q. It reads freed heap blocks only: not stacks, registers or the slot table.

## Hand-over

Closed: sc-wipe-key-copy, sc-wipe-slots, sc-wipe-accept (with cl-zeroise3, whose `accept_keyed` is the one kept: it ensures
`pair_zeroed`). Open: sc-wipe-rsa-ints (done, but by test only), sc-wipe-owners, sc-wipe-padding (new).

`requires` that are new: `drop_slot` (the slot is in the table and empty, which its one caller ensured already), and those of the new
private fns (`accept_keyed`, `zero_slot`, `prod_step`, `key_rsa_judge`, `lemma_c_mul_le`).

`ensures` and specs that read differently:
- every `drop_empty` borrows instead of taking the value; `QuicServerApi`'s also ensures `qs_forgotten`;
- `drop_slot`: `slots@ ==` where it said `slots ==`;
- the exact cost specs grew by the wipes: `c_mul`, `c_lt`, `c_add`, `c_mul_w`, `c_pow_bit`, `c_modpow_is_one`, `c_factor_cheap_x`,
  `c_prod_step`, `c_prod_eq`, `c_lucas_step`, `c_check_node`, `c_congruent`, `c_rsa_arith_ok`, `c_limbs_to_be_n`, `c_rsasp1`
  (the signer's pinned MIR step count with them);
- `load::big::mul_small` and `shl8` are gone, with their specs and lemmas.

Not run on the last tree: shell whole, and ct-check since the signer's steps were re-pinned (its one failure before that was the pin).
`quic::conn::Connection::rewrite_stale`, which this branch does not touch, takes 7.53M on seed 4.

## Stopped at 05:45 UTC 2026-12-28 (usage limit): not handed over as Ready

Done, pushed: cl-zeroise3's branch merged (one `accept_keyed`); sc-wipe-rsa-ints open again; the signer's step pin (380290606) and the
crypto step budget (398465013) set from the first ct-check on the merged tree; TRUSTED.md's signing CPU line (cl-zeroise3's numbers,
4096 bits and the whole handshake not measured again). `quick.sh crypto/rsa quictls/qsg::accept` ok.

Left, not run on the merged tree: a whole ct-check after the re-pin (stopped part way), the cheap gates, `cargo test`, the rlimit seeds.

Next: run those four; if green, hand over the tip. The master-theorem work is in `docs/areas/wip-master.md`.

