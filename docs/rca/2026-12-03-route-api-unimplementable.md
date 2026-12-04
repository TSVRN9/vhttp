# RCA: `RouteApi` could not be implemented as frozen (scaffold SC-1a, found by fill F-QR)

Status: fixed in phase-sc-fqr under the coordinator's §7.5 rulings of 2026-12-03 (interface commit first, then the
fill that verifies against it).

- **Defect.** Two methods of `quic::api::route::RouteApi` (Task 20) asked for more than any implementation can give:
  1. `apply(Add(k))` had no bound on `k`'s length. `add_cid` forced `ok == true` for every fresh key under the caps,
     so a key of any length had to be stored and compared, which costs Ω(|k|) against `x_route_op(n)`, a bound with
     no `d` term. Under an honest `mem_len`, 512 such keys also break `lemma_wf`'s `mem_len() <= route_mem_cap()`.
  2. `new(Tracked(b))` took no key, but the design (§9.4, `bind-siphash`) keys the reset-token index by a random secret
     drawn at boot. A sans-IO constructor has no randomness. A constant key would have verified and left
     `bind-siphash` falsely closed.
  A third, smaller one: `x_route_remove`'s comment cited a per-connection token cap that no clause states.
- **Escape.** Task 20's witness (`sat_RouteApi`) shows that each method's ensures is satisfiable on some view and
  input (§7.3), not that one body meets every ensures for every input within the stated cost and memory. Verus
  accepts a body that does not tick for the bytes it loops over, so a cost bound with a missing `d` term passes
  Verus. It fails only ctmir's fact 1 (§6.3), which runs on fills, not on traits. No check compared the trait's
  parameters with what the design says the body needs (the key).
- **Class.** New: C25, *an unimplementable contract*: an interface whose cost or memory bound does not cover an
  unbounded input it accepts, or whose signature withholds an input its specified implementation needs.
- **Catch.** A proof obligation: the fill verifying against the frozen trait unchanged (§7.5). That proof is what
  found both defects. `mem_len` is counted in lengths (T7), so an unbounded stored input cannot meet a closed cap.
  The fix adds `k.len() <= MAX_CID_LEN` to `add_cid` (RFC 9000 §17.2) and `keys_short` to `table_wf`, which
  `lemma_wf` exports. It also adds `key: &[u8; 16]` to `new`, drawn by `shell::Server::boot` from `Io::random` and
  recorded as a `Rand` event. Until every trait has its fill, a trait task lists, per method, the inputs its cost and
  memory bounds do not bound.
- **Note (the token compare).** The fill first keyed the token trie's second and third levels by the token's raw
  words, compared with ordinary branches after a match of the keyed SipHash. So the "final 16-byte compare is constant
  time" of §9.4 was not met. Fixed in the same fill (coordinator, 2026-12-03): the levels are keyed by the words
  XORed with SipHash masks of fixed tags under the boot key (`crypto::siphash::token_key`, a CT root). No index
  comparison then touches a raw token byte, and the key stays injective (`lemma_token_key_inj`).
