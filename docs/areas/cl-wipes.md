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
