//! A wrong budget marker (review R3): `budget::tick` of another signature (one parameter); lowering refuses it.

pub mod budget {
    #[inline(never)]
    pub fn tick(_k: u64) {}
}
