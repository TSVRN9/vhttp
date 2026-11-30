fn main() { if std::env::var("PROFILE").as_deref() == Ok("release") { println!("cargo:rustc-cfg=target_shipped"); } }
