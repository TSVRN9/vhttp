# The configuration's key came out of the chains' `Vec` by a swap (2026-12-22, cl-membound2)

- **Defect**: 88d408cb gave `ServerConfig` its keys in a fixed array and moved each out of `Vec<CertChain>` with
  `set_and_swap`. ct-check's secret-reach check has no model of the swap's intrinsic, so one unlisted fn took 159 other
  sites with it (`site-global-pointer`), and `Some(c)`, a config holding the key inline, was live across an erased `Ghost`
  call whose unwind drops it by its tag. `load_end`'s wipe of a refused key swapped too. The code was right; the claim that
  the secret reaches only reviewed code no longer held. Older than this: the P-256 key was also left in the freed `Vec`'s
  buffer.
- **Escape**: the work was proved and tested with `dev.sh` and `quick.sh CRATE`, which run no ct-check, and the first full
  run stopped at a stale step pin before the secret-reach check.
- **Class**: C17 (secret hygiene: a memory change checked only for memory).
- **Catch**: ct-check, as it is: no rule or list of it was widened. `CertChain` holds its key in ghost and
  `build_config` takes the keys in the array they stay in (`keys_match`), so no secret octet lies in a chain's buffer and
  nothing is swapped; `Octets::wipe` zeroes in place. The secret now reaches 173 fns (206 before), and one reviewed
  exclusion (`one_masks`) is gone: the pin is 27.
- **Evidence**: ct-check's failing lines on 2d631fe0 (`fail unlisted loader std::intrinsics::typed_swap_nonoverlapping`,
  `.. drop_glue::<std::option::Option<tls::config::ServerConfig>>`), and none after.

Found by the same run: gate-demos' "a hand-edited static table" edited nothing, because 290baa3d had removed the line its
`sed` looked for; the demo said so (`the gate PASSED the bad input`), but nobody had run it since. It now appends a line,
which no change of the file can make a no-op.
