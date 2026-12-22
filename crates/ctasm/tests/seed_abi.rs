//! `abi_for` over ctmir's tiny.json fixture (sanity only; the guarantee is `abi_for`'s ensures).
use ctasm::seed::ArgAbi;
use ctasm::seed_abi::abi_for;
use ctmir::json::parse;
use ctmir::schema::decode;

#[test]
fn tiny_abis() {
    let m = decode(parse(include_bytes!("../../ctmir/tests/data/tiny.json")).unwrap()).unwrap();
    let at = |name: &str| abi_for(&m, m.insts.iter().position(|i| i.name == name.as_bytes()).unwrap()).unwrap();
    // `tiny(a: &[u8; 4], i: usize) -> u8`
    let f = at("tiny::tiny");
    assert!(f.args == vec![ArgAbi::Direct { size: 8 }, ArgAbi::Direct { size: 8 }] && f.ret == ArgAbi::Direct { size: 1 });
    assert!(f.symbol.ends_with(b"4tiny4tiny"));
    // `opt(b: bool) -> Option<u8>`
    let f = at("tiny::opt");
    assert!(f.args == vec![ArgAbi::Direct { size: 1 }] && f.ret == ArgAbi::Pair { a: 1, b: 1 });
    assert!(abi_for(&m, m.insts.len()).is_none());
}
