pub use revmac2;
#[macro_export]
macro_rules! dbg_false { ($y:ident) => { #[cfg(debug_assertions)] { $y = 7; } }; }
#[macro_export]
macro_rules! outer2 { ($y:ident) => { $crate::revmac2::inner2!($y) }; }
#[macro_export]
macro_rules! call_m { ($m:ident, $p:ident) => { $m!($p) }; }
