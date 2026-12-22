# Label certificate: what the search found

From an unverified Python search and checker (a mirror of leak_ct, leak_ca, leak_cc). Nothing here is proved, and the rule
changes below are proposals.

With the source changes of "Layouts" simulated and four rules loosened, 14,626 of 14,642 instances pass; 16 sites do not.
The same certificate under the current rules: 14,580 pass, 63 sites. Without the simulated changes the search does not finish.

## The 16 sites

- Releases that are not one integer (13): the rule only makes a primitive result public (`aret`).
  - bool with `Ghost`: rsa_front bb13, rsa_primes_x bb3, bb6, bb9. Return a plain bool.
  - bytes to release through `declassify`: pem bb0, pkcs8 bb3, key_cert bb3, protect_bytes_b bb15, open_one bb0 (tag, number
    and byte too), rsa_pss_sha256_sign bb3, sign_ecdsa bb1 (the option tag too).
  - the decoded key must stay secret: b64 bb4, pkcs8 bb10. Release the bool only; the data goes out by another parameter.
- Key file: load_back bb2. Read the key by its own fn, into its own Vec, and put that fn in `src`.
- Branch on a secret: ServerHandshake::fin_done_b bb7 (Finished MAC). Declassify that bool.
- Vec growth: copy_nonoverlapping::<u8> bb6 (Vec of SlotG, Vec of OutPacket): a byte count might cut a pointer.

## Sources

`src` marks nothing today: keyfile_x and p256_ecdh make no read, and one random pool serves public and secret bytes. Key
randomness needs its own draw fn in `src`. The option tag of p256_ecdh was assumed public; if not, flight_kx_b branches on it.

## Layouts

- Enums that overlap a secret with public data: TlsEvent, Result<[u8; 32], u64>. Box the secret, or use separate fields.
- Secret arrays in a large struct, passed by reference: copy to a local first (sha256_block's block, aes::expand_key's key,
  quic::aead::nonce's iv, both secrets of on_secrets).

## Rules that look too strict (refused sites if that one is left as it is)

- smear (56): when `lo + st >= hi`, the position is exact: `hi = lo + 1`.
- aop (22): bytes of a constant without provenance are N.
- pstep (17): use a known array length from a range of positions too: `lo .. hi + (n - 1) * z`.
- mv1 (16 sites, 21 instances): allow a cut word if the target `Pd` is lo 0, st 1, hi top. Believed sound since a mixed word
  keeps a provenance only if all 8 bytes share it; must be proved.

Not exercised: hot instances, K cells at system calls, wq_ok as a whole, the root's aenter.
