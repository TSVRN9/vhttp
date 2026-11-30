//! Roots over the wrong byteq stub (tools/ct-fixtures/rel-bad/manifest.txt, expected-cost-rel-bad.txt).

/// R3: a call of a marked fn of another signature is refused.
#[inline(never)]
pub fn bad_tick() {
    byteq::budget::tick(1);
}
