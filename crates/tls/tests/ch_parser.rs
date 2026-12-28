//! Sanity: the exec ClientHello machine's verdict agrees with `parse_client_hello` on a few bodies.
mod common;

use common::*;
use tls::ch_parser::ChParser;
use tls::client_hello::parse_client_hello;
use tls::config::ServerConfig;
use vstd::prelude::Ghost;

fn drive(cfg: &ServerConfig, body: &[u8]) -> Option<u64> {
    let tab = cfg.schemes();
    let mut p = ChParser::new(true, vstd::prelude::Tracked::assume_new());
    for &b in body {
        p.step(b, tab, Ghost::assume_new(), None);
    }
    p.finish(None).alert
}

fn expect(cfg: &ServerConfig, body: &[u8]) {
    let want = parse_client_hello(body).err();
    assert_eq!(drive(cfg, body), want);
}

#[test]
fn agrees_with_parse_client_hello() {
    let cfg = ecdsa_cfg();
    let good = h3_ch(&[(0x17, vec![4; 65])], |_| {});
    expect(&cfg, &good[4..]);
    // truncated and extended bodies
    expect(&cfg, &good[4..good.len() - 1]);
    expect(&cfg, &good[4..good.len() - 40]);
    let mut longer = good[4..].to_vec();
    longer.push(0);
    expect(&cfg, &longer);
    // a malformed key share and a missing extension
    expect(&cfg, &h3_ch(&[(0x17, vec![4; 10])], |_| {})[4..]);
    expect(&cfg, &h3_ch(&[(0x17, vec![4; 65])], |e| e.retain(|(t, _)| *t != 0x2b))[4..]);
    expect(&cfg, &h3_ch(&[(0x17, vec![4; 65])], |e| e.retain(|(t, _)| *t != 0x39))[4..]);
}
