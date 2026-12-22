//! `RouteTable` (the `RouteApi` fill) against the linear `CidTable` it replaces: the same updates and datagrams give the
//! same results. In plain Rust the budget is erased, so the test passes `Tracked::assume_new()` (tests are sanity checks
//! and carry no claim, rule 10).
use quic::api::route::RouteApi;
use quic::route::table::RouteTable;
use quic::route::*;
use vstd::prelude::*;

/// `quic::route::route` on `d`'s first header and Version Negotiation answer.
fn route(d: &[u8], t: &CidTable) -> Route {
    let h = quic::header::parse_header(d, quic::cid::LOCAL_CID_LEN, Tracked::assume_new());
    quic::route::route(d, &h, quic::stateless::version_negotiation(d, Tracked::assume_new()), t)
}

fn short(dcid: &[u8]) -> Vec<u8> {
    [&[0x40][..], dcid, &[0u8; 20]].concat()
}

fn with_tail(tail: [u8; 16]) -> Vec<u8> {
    [&[0x40u8; 30][..], &tail[..]].concat()
}

fn initial(dcid: &[u8]) -> Vec<u8> {
    let mut d = vec![0xc0, 0, 0, 0, 1, dcid.len() as u8];
    d.extend_from_slice(dcid);
    d.extend_from_slice(&[0, 0, 0x40, 0x10]);
    d.resize(1200, 0);
    d
}

fn vn() -> Vec<u8> {
    let mut d = vec![0xc0, 0xa, 0xb, 0xc, 0xd, 4, 1, 2, 3, 4, 2, 5, 6];
    d.resize(1200, 0);
    d
}

#[test]
fn agrees_with_cid_table() {
    let mut old = CidTable::new();
    let mut new = RouteTable::new(&[9u8; 16], Tracked::assume_new());
    let mut ups: Vec<(u64, CidUpdate)> = Vec::new();
    for c in 0..120u64 {
        for j in 0..6u8 {
            ups.push((c, CidUpdate::Add(vec![c as u8, j, 1, 2, 3, 4, 5, 6])));
        }
        ups.push((c, CidUpdate::AddToken([c as u8; 16])));
        ups.push((c, CidUpdate::AddToken([c as u8 ^ 0x80; 16])));
    }
    ups.push((3, CidUpdate::Add(vec![0x55; 21])));
    ups.push((3, CidUpdate::Remove(vec![3, 0, 1, 2, 3, 4, 5, 6])));
    ups.push((4, CidUpdate::Remove(vec![3, 1, 1, 2, 3, 4, 5, 6])));
    ups.push((5, CidUpdate::RemoveToken([5u8; 16])));
    ups.push((5, CidUpdate::RemoveToken([6u8; 16])));
    ups.push((1000, CidUpdate::AddToken([0xee; 16])));
    for (c, u) in &ups {
        assert_eq!(old.apply(*c, u), new.apply(*c, u, Tracked::assume_new()), "{c}");
    }
    let probe = |old: &CidTable, new: &RouteTable| {
        let mut ds = vec![vn(), initial(&[0x77; 8]), initial(&[3, 0, 1, 2, 3, 4, 5, 6]), initial(&[0x77; 20])];
        for c in 0..120u8 {
            ds.push(short(&[c, 1, 1, 2, 3, 4, 5, 6]));
            ds.push(with_tail([c; 16]));
            ds.push(with_tail([c ^ 0x80; 16]));
        }
        ds.push(with_tail([0xee; 16]));
        for d in &ds {
            assert_eq!(route(d, old), new.lookup(d, Tracked::assume_new()));
        }
        assert_eq!(old.has_room(), new.has_room(Tracked::assume_new()));
    };
    probe(&old, &new);
    for c in [5u64, 3, 1000, 50, 77, 77] {
        old.remove_conn(c);
        new.remove_conn(c, Tracked::assume_new());
        probe(&old, &new);
    }
    assert!(new.apply(200, &CidUpdate::Add(vec![9; 8]), Tracked::assume_new()));
}
