//! The coverage report (`cover::cover_pipeline`) over `data/cover-*.json`, MIR dumps of a small binary `os` (data/cover.rs is
//! the source). What `Ok((_, true))` means is proved (`cover::covers`); these runs show that the reviewed file decides.
use ctmir::cover::cover_pipeline;

const BASE: &[u8] = include_bytes!("data/cover-base.json");
const MORE: &[u8] = include_bytes!("data/cover-more.json");
const WANT: &str = include_str!("data/cover-expected.txt");

fn go(d: &[u8], pin: &str) -> Result<(String, bool), String> {
    let s = |b| String::from_utf8(b).unwrap();
    cover_pipeline(d, &vec![b"translate-crate os\n".to_vec()], pin.as_bytes()).map(|(r, ok)| (s(r), ok)).map_err(s)
}

#[test]
fn as_reviewed() {
    let (r, ok) = go(BASE, WANT).unwrap();
    assert!(ok, "{r}");
    // the one fn that uses a raw pointer has a line; its callee and the others the model holds have none, nor has the uncalled one
    assert!(r.starts_with("out os::outside: ") && r.lines().count() == 1, "{r}");
}

#[test]
fn a_fn_that_left_the_model() {
    let (r, ok) = go(MORE, WANT).unwrap();
    assert!(!ok && r.lines().any(|l| l.starts_with("out os::on: ")), "{r}");
}

#[test]
fn a_line_too_many() { assert!(!go(BASE, &format!("{WANT}out os::inside: no longer true\n")).unwrap().1); }

#[test]
fn no_main() { assert!(go(include_bytes!("data/fwd-base.json"), WANT).is_err()); }
