# cl-zeroise3: the rest of the secret zeroing (tr-43, sc-wipe-accept)

| secret | wiped in | what holds it |
|---|---|---|
| `accept`'s Initial pair (public values, RFC 9001 §5.2) | `quictls` `accept_keyed` | ensures `pair_zeroed`, on the refusal too |
| the configuration's keys | `tls::config::ServerConfig::into_forgotten`, called by `serve_keyed` after `run` | its ensures (`key_forgotten` of every chain); the call by nothing (sc-wipe-exit) |
| P-256 points: the addition's temporaries, the window's, the table entries kept by the lookup, 1/Z | `crypto::p256` `point_add_ct`, `fe_cross`, `window_ct`, `lookup_ct`, `scalar_mult_ct`, `to_affine` | the calls (no ensures: locals) |
| RSA limb arrays (n is a secret prime in the loader's checks) | `crypto::rsa` `rsasp1`, `pow_step_ct`; `crypto::bignum` `mont_mul_n`, `cond_sub`, `pow2_mod` | the calls |

Cost, release, one machine: none measurable (ECDSA sign 253 µs before, 247 µs after; RSA-2048 11.0 ms and 11.2 ms). With wipes in
`crypto::mont` as well it was 300 µs, for nothing (sc-wipe-copies).

A wipe does not need a `Drop`: an owner that is done with a value takes it by value and hands back its parts zeroed. That works
where a type invariant forbids writing zeros in place.
