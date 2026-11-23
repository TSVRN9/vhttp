/// The fixture's budget (byteq::budget::Budget).
pub struct Budget {
    n: u64,
}

impl Budget {
    pub fn mint(n: u64) -> Budget {
        Budget { n }
    }

    pub fn tick(&mut self) {
        self.n -= 1;
    }
}
