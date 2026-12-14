#[macro_export]
macro_rules! inner2 { ($y:ident) => { #[cfg(debug_assertions)] { $y = 5; } }; }
