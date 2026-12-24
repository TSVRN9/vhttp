# Area: secrets left where they were moved or copied from (phase-cl-wipeerr2)

It finishes docs/areas/cl-wipeerr.md after its review (docs/rca/2026-12-23-key-file-on-refusal.md, points 5 to 7).

## What was decided

- **A signing key holds no secret octet inline.** `SigningKey::EcdsaP256` is a `Vec<u8>`, as RSA's d, p and q are. A `Vec` rather than a
  `Box<[u8; 32]>`: the constant-time checks model `Vec` and refuse `Box`, and `p256_ecdsa_sign` takes a slice already.
- **Check by borrow, take once.** `build_config(&chains)` gives `ConfigTables`; `ServerConfig::new(chains, tables)` cannot fail. `load_own` calls it
  last, so a refusal finds the key in the caller's `Vec`, where `load_end` zeroes it. Nothing is taken back out of a configuration.
- **Packet keys are lent.** The opening half of quic takes `&[Option<&KeyPair>; 3]`. Its deep view is that of the owned array, so no
  contract changed but the parameter's type. `gate_keys` and `one_rtt_only` choose pointers.
- **`boot` owns its three keys**; `boot_keys` writes into them.

## Every buffer whose elements hold a secret inline

| buffer | secret | moved or grown? |
|---|---|---|
| shell `UnitsG::slots: Vec<Option<SlotG<S>>>` | a connection's packet keys, key phase, CID key | never grown (full length at boot) and freed only with the server; each unit swaps a connection out and back: row sc-wipe-slots |
| quic `LocalCids::active`, `ever` | reset tokens | grown by push; the peer is sent them, and the static key they come from is wiped by `Drop` |
| quic `PeerCids::active`, `RouteTable::tokens`, `Connection::tokens_registered` | the peer's reset tokens | they are the peer's; not counted as ours to wipe |

Pointers only, so a move leaves nothing: `Vec<CertChain>`, `Vec<PemBlock>`, the primality certificate's `Vec<Node>` and `Vec<Factor>`,
`CapVec<TlsEvent>` (`Box<Traffic>`). Found by a grep over crypto, tls, quic, quictls, shell, loader, h3 and byteq for a `Vec`, `CapVec`, `SmallQ` or
`Box` of anything but integers; no gate keeps it.

## Every copy of a packet key

Found by the compiler: `Copy` taken off `PacketKeys` and `KeyPair` in a throwaway tree, quic and quictls built. What is left is an
install or a rotation into a slot whose wipe is proved: `KeyPhase::rotate` (three), `place_keys` and `install_1rtt`
(quictls apply.rs), `accept`'s hand-over to `start_tls`. Taking `Copy` off for good is row sc-wipe-key-copy.

## Checked by running

crates/loader/tests/freed.rs: an allocator that reads each block as it is freed. P-256: none holds a part of d, over a start and nine refusals.
RSA: the checks' own integers do (one block d; thousands p and q), as TRUSTED.md says: row sc-wipe-rsa-ints.
