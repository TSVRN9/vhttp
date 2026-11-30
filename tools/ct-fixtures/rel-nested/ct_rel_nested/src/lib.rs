//! Roots over the nested-tick byteq stub (tools/ct-fixtures/rel-nested/manifest.txt, expected-cost-rel-nested.txt).

/// R2: `budget`'s loop is paid only by the nested `tick`, which is no marker: `UnpaidCycle`.
#[inline(never)]
pub fn nested_tick_loop(n: u64) {
    byteq::budget(n);
}
