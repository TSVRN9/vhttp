use h3::codes::H3_MESSAGE_ERROR;
use h3::message::*;
use h3::qpack::field_section::FieldLine;

fn fl(n: &str, v: &str) -> FieldLine {
    FieldLine { name: n.as_bytes().to_vec(), value: v.as_bytes().to_vec() }
}

fn pairs(v: &[FieldLine]) -> Vec<(Vec<u8>, Vec<u8>)> {
    v.iter().map(|f| (f.name.clone(), f.value.clone())).collect()
}

fn base() -> Vec<FieldLine> {
    vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":authority", "example.com"), fl(":path", "/")]
}

fn with(extra: Vec<FieldLine>) -> Vec<FieldLine> {
    let mut v = base();
    v.extend(extra);
    v
}

#[test]
fn valid_get() {
    let f = with(vec![fl("accept", "*/*")]);
    match validate_request(&f).0 {
        Ok(RequestHead::Request(r)) => {
            assert_eq!(r.method, b"GET");
            assert_eq!(r.scheme, b"https");
            assert_eq!(r.authority, b"example.com");
            assert_eq!(r.path, b"/");
            assert_eq!(pairs(&r.headers), pairs(&[fl("accept", "*/*")]));
        }
        _ => panic!("expected Request"),
    }
}

fn err(f: Vec<FieldLine>) {
    assert!(matches!(validate_request(&f).0, Err(H3_MESSAGE_ERROR)));
}

#[test]
fn malformed_cases() {
    err(with(vec![fl("Accept", "x")]));
    err(with(vec![fl("accept", "x ")]));
    err(with(vec![fl("accept", "x\ry")]));
    err(with(vec![fl("accept", "*/*"), fl(":path", "/")]));
    err(with(vec![]).into_iter().chain([fl(":path", "/b")]).collect());
    err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":authority", "a"), fl(":path", "/"), fl(":protocol", "x")]);
    err(vec![fl(":method", "GET"), fl(":authority", "a"), fl(":path", "/")]);
    err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":authority", "a"), fl(":path", "")]);
    err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":authority", "user@host"), fl(":path", "/")]);
    err(with(vec![fl("connection", "close")]));
    err(with(vec![fl("te", "gzip")]));
    err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":authority", "a"), fl(":path", "/"), fl("host", "b")]);
    err(with(vec![fl("content-length", "12a")]));
    err(with(vec![fl("content-length", "3"), fl("content-length", "4")]));
    err(with(vec![fl("content-length", "99999999999999999999")]));
    err(with(vec![fl("content-length", "")]));
    err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":path", "/")]);
    err(with(vec![fl("host", "a"), fl("host", "a")]));
}

/// RFC 9114 §4.1.2, §4.3.1: `:method` is a token (RFC 9110 §9.1), `:path` starts with `/` or is an OPTIONS request's `*`.
#[test]
fn pseudo_values() {
    let rq = |m: &str, p: &str| vec![fl(":method", m), fl(":scheme", "https"), fl(":authority", "a"), fl(":path", p)];
    for (m, p) in [
        ("GET", "foo"),
        ("GET", "*"),
        ("GET", "?q"),
        ("GET", "https://a/"),
        ("GET", ""),
        ("OPTIONS", ""),
        ("OPTIONS", "**"),
        ("OPTIONS", "*/"),
        ("options", "*"),
        ("OPTION", "*"),
        ("OPTIONSX", "*"),
        ("G T", "/"),
        ("G\tT", "/"),
        ("GET,", "/"),
        ("G(T", "/"),
        ("G\u{e9}T", "/"),
        ("", "/"),
    ] {
        err(rq(m, p));
    }
    for (m, p) in [("GET", "/"), ("GET", "/a b?*"), ("OPTIONS", "*"), ("OPTIONS", "/"), ("m-Search!", "//"), ("0", "/*")] {
        assert!(validate_request(&rq(m, p)).0.is_ok(), "{m} {p}");
    }
}

/// RFC 9110 §4.2.1, §4.2.2: an http or https URI with an empty host is invalid, with a port or without; an empty port
/// (RFC 3986 §3.2.3) and an IP-literal are not.
#[test]
fn empty_host() {
    let rq = |s: &str, n: &str, a: &str| vec![fl(":method", "GET"), fl(":scheme", s), fl(":path", "/"), fl(n, a)];
    let au = |s: &str, a: &str| vec![fl(":method", "GET"), fl(":scheme", s), fl(":authority", a), fl(":path", "/")];
    for a in ["", ":", ":443", ":x", "::1"] {
        for s in ["http", "https", "HTTPS"] {
            err(au(s, a));
            err(rq(s, "host", a));
            let mut both = au(s, a);
            both.push(fl("host", a));
            err(both);
        }
    }
    for a in ["a", "a:", "a:443", "[::1]", "[::1]:443"] {
        assert!(validate_request(&au("https", a)).0.is_ok(), "{a}");
        assert!(validate_request(&rq("https", "host", a)).0.is_ok(), "{a}");
    }
    // The rule is http's and https's own.
    assert!(validate_request(&au("ftp", ":443")).0.is_ok());
}

#[test]
fn accepted_variants() {
    assert!(validate_request(&with(vec![fl("te", "trailers"), fl("content-length", "3"), fl("content-length", "3")])).0.is_ok());
    let f = vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":path", "/"), fl("host", "h")];
    match validate_request(&f).0 {
        Ok(RequestHead::Request(r)) => assert_eq!(r.authority, b"h"),
        _ => panic!(),
    }
    assert_eq!(content_length(&with(vec![fl("content-length", "0042")])).0, Some(42));
    assert_eq!(content_length(&base()).0, None);
    assert!(validate_trailers(&[fl("x-sum", "1")]).0);
    assert!(!validate_trailers(&[fl(":path", "/")]).0);
    assert!(!validate_trailers(&[fl("X", "1")]).0);
}

#[test]
fn connect() {
    let f = vec![fl(":method", "CONNECT"), fl(":authority", "example.com:443")];
    match validate_request(&f).0 {
        Ok(RequestHead::Connect { authority }) => assert_eq!(authority, b"example.com:443"),
        _ => panic!("expected Connect"),
    }
    let mut g = f;
    g.push(fl(":path", "/"));
    err(g);
    // RFC 9114 §4.4, RFC 9110 §9.3.6: authority-form, host ":" port, no userinfo.
    for a in ["[::1]:443", "h:1", "example.com:443"] {
        let f = vec![fl(":method", "CONNECT"), fl(":authority", a)];
        assert!(matches!(validate_request(&f).0, Ok(RequestHead::Connect { .. })), "{a}");
    }
    for a in ["u@h:443", "h", "h:", ":443", "h:4a", "h:44 ", ""] {
        err(vec![fl(":method", "CONNECT"), fl(":authority", a)]);
    }
}

#[test]
fn cookie_merge() {
    let f = with(vec![fl("cookie", "a=1"), fl("accept", "x"), fl("cookie", "b=2")]);
    match validate_request(&f).0 {
        Ok(RequestHead::Request(r)) => {
            assert_eq!(pairs(&r.headers), pairs(&[fl("cookie", "a=1; b=2"), fl("accept", "x")]))
        }
        _ => panic!(),
    }
}

fn headers_of(f: &[FieldLine]) -> Vec<(Vec<u8>, Vec<u8>)> {
    match validate_request(f).0 {
        Ok(RequestHead::Request(r)) => pairs(&r.headers),
        _ => panic!("expected Request"),
    }
}

/// RFC 9114 §4.2.1's merge, written plainly: each cookie value after the first joins the first with "; ".
fn model_merge(f: &[FieldLine]) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut out: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    for l in f.iter().filter(|l| !l.name.starts_with(b":")) {
        match out.iter_mut().find(|(n, _)| n == b"cookie") {
            Some((_, v)) if l.name == b"cookie" => {
                v.extend_from_slice(b"; ");
                v.extend_from_slice(&l.value);
            }
            _ => out.push((l.name.clone(), l.value.clone())),
        }
    }
    out
}

#[test]
fn cookie_first_after_other_fields() {
    let f = with(vec![fl("accept", "x"), fl("date", "d"), fl("cookie", "a=1"), fl("te", "trailers"), fl("cookie", "b=2")]);
    let want = vec![
        (b"accept".to_vec(), b"x".to_vec()),
        (b"date".to_vec(), b"d".to_vec()),
        (b"cookie".to_vec(), b"a=1; b=2".to_vec()),
        (b"te".to_vec(), b"trailers".to_vec()),
    ];
    assert_eq!(headers_of(&f), want);
}

#[test]
fn cookie_single_line() {
    let f = with(vec![fl("accept", "x"), fl("cookie", "a=1")]);
    assert_eq!(headers_of(&f), pairs(&[fl("accept", "x"), fl("cookie", "a=1")]));
}

#[test]
fn cookie_empty_values() {
    let f = with(vec![fl("cookie", ""), fl("accept", "x"), fl("cookie", ""), fl("cookie", "c")]);
    assert_eq!(headers_of(&f), pairs(&[fl("cookie", "; ; c"), fl("accept", "x")]));
    assert_eq!(headers_of(&with(vec![fl("cookie", "")])), pairs(&[fl("cookie", "")]));
}

#[test]
fn cookie_alternating_matches_model() {
    let extra: Vec<FieldLine> = (0..100)
        .map(|i| if i % 2 == 0 { fl("cookie", &format!("k{i}={}", "v".repeat(i % 7))) } else { fl("x-n", &i.to_string()) })
        .collect();
    let f = with(extra);
    let got = headers_of(&f);
    assert_eq!(got, model_merge(&f));
    assert_eq!(got.len(), 51);
}

#[test]
fn response_check() {
    let r = |s: u16, n: &str, v: &str| Response { status: s, headers: vec![fl(n, v)], body: vec![] };
    assert!(check_response(&r(200, "content-type", "text/plain"), false));
    assert!(!check_response(&r(99, "content-type", "text/plain"), false));
    assert!(!check_response(&r(600, "content-type", "text/plain"), false));
    assert!(!check_response(&r(200, "Content-Type", "text/plain"), false));
    assert!(!check_response(&r(200, "connection", "x"), false));
    assert!(!check_response(&r(200, ":status", "200"), false));
    // RFC 9114 §4.2: TE is allowed only in a request header.
    assert!(!check_response(&r(200, "te", "trailers"), false));
    assert!(!check_response(&r(200, "te", "gzip"), false));
}

#[test]
fn hardening() {
    err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":path", "/"), fl("host", "user@h")]);
    err(vec![fl(":method", "GET"), fl(":scheme", "HTTPS"), fl(":path", "/")]);
    err(vec![fl(":method", "GET"), fl(":scheme", "HtTp"), fl(":path", "/")]);
    assert!(!validate_trailers(&[fl("connection", "x")]).0);
    assert!(!validate_trailers(&[fl("te", "trailers")]).0);
    assert!(validate_trailers(&[fl("x-t", "1")]).0);
    err(vec![fl(":method", ""), fl(":scheme", "https"), fl(":authority", "a"), fl(":path", "/")]);
    err(vec![fl(":method", "CONNECT"), fl(":scheme", "https"), fl(":authority", "a:1")]);
}

/// RFC 9114 §4.1.2: a `:scheme` RFC 3986 §3.1 does not allow, or an `:authority` §3.2 does not, is an invalid value.
#[test]
fn scheme_and_authority_grammar() {
    let rq = |s: &str, a: &str| vec![fl(":method", "GET"), fl(":scheme", s), fl(":authority", a), fl(":path", "/")];
    for s in ["https", "HTTP", "ftp", "a", "coap+tcp", "z39.50r", "a-b"] {
        assert!(validate_request(&rq(s, "h")).0.is_ok(), "{s}");
    }
    for s in ["", "1x", "+a", "a b", "a:", "h_t", "https ", "a\u{e9}"] {
        err(rq(s, "h"));
    }
    let good = [
        "h", "h:", "h:80", "h:99999", "a.b-c_d~e", "%41%2fx", "!$&'()*+,;=", "1.2.3.4", "999.1", "[::]", "[::1]:443", "[1:2:3:4:5:6:7:8]",
        "[1:2:3:4:5:6:7::]", "[::2:3:4:5:6:7:8]", "[1::8]", "[::ffff:1.2.3.4]", "[1:2:3:4:5:6:1.2.3.4]:1", "[ABCD::ef01]", "[v1.a:b]", "[VfF.~]",
    ];
    let bad = [
        "a b", "h:xyz", "h:1:2", "h/", "h?", "h#", "h\"", "h<", "h\\", "%", "%4", "%4g", "a%", "h%2:1", "\u{e9}", "[", "[]", "]", "[::1", "::1]", "[::1]x",
        "[::1]:x", "x[::1]", "[[::1]]", "[1:2:3:4:5:6:7]", "[1:2:3:4:5:6:7:8:9]", "[1:2:3:4:5:6:7::8]", "[1::2::3]", "[:::]", "[:1::]", "[1:]",
        "[12345::]", "[g::]", "[::1.2.3]", "[::1.2.3.4.5]", "[::1.2.3.256]", "[::01.2.3.4]", "[::1.2.3.4:5]", "[1.2.3.4::]", "[1:2:3:4:5:6:7:1.2.3.4]",
        "[1.2.3.4]", "[v.a]", "[v1a]", "[v1.]", "[vg.a]", "[fe80::1%25eth0]",
    ];
    for a in good {
        for s in ["https", "ftp"] {
            assert!(validate_request(&rq(s, a)).0.is_ok(), "{s} {a}");
        }
    }
    for a in bad {
        for s in ["https", "ftp"] {
            err(rq(s, a));
        }
        err(vec![fl(":method", "CONNECT"), fl(":authority", &format!("{a}:1"))]);
        err(vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":path", "/"), fl("host", a)]);
    }
    // Userinfo is refused for http and https only.
    for (a, ok) in [("u:p%40@h:1", true), ("@h", true), ("u@", true), ("u@v@h", false), ("u%4@h", false), ("u/@h", false), ("u@h:x", false)] {
        assert_eq!(validate_request(&rq("ftp", a)).0.is_ok(), ok, "{a}");
        err(rq("https", a));
    }
}

/// The bracketed addresses it takes are those the standard library's parser takes (RFC 4291 §2.2, the same forms).
#[test]
fn ipv6_as_std() {
    let parts = ["1", "ab", "0000", ":", ":", "::", "1.2.3.4", "0.0.0.0", "10.255.1", "f:f", "1:2:3", "12345"];
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut took = 0;
    for _ in 0..200_000 {
        let mut a = String::new();
        let mut n = 0;
        loop {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            a.push_str(parts[(x >> 20) as usize % parts.len()]);
            n += 1;
            if n == 12 || (x >> 40) % 7 == 0 {
                break;
            }
        }
        let std = a.parse::<std::net::Ipv6Addr>().is_ok();
        let rq = vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":authority", &format!("[{a}]")), fl(":path", "/")];
        assert_eq!(validate_request(&rq).0.is_ok(), std, "{a}");
        took += std as u32;
    }
    assert!(took > 1000, "{took}");
}

/// The budgeted `validate_request`, with a fresh budget.
fn validate_request(f: &[h3::qpack::field_section::FieldLine]) -> (Result<h3::message::RequestHead, u64>, ()) {
    (h3::message::validate_request_b(f, vstd::prelude::Tracked::assume_new()), ())
}

/// The budgeted `validate_trailers`, with a fresh budget.
fn validate_trailers(f: &[h3::qpack::field_section::FieldLine]) -> (bool, ()) {
    (h3::message::validate_trailers_b(f, vstd::prelude::Tracked::assume_new()), ())
}

/// The budgeted `content_length`, with a fresh budget.
fn content_length(f: &[h3::qpack::field_section::FieldLine]) -> (Option<u64>, ()) {
    (h3::message::content_length_b(f, vstd::prelude::Tracked::assume_new()), ())
}

/// The budgeted `check_response`, with a fresh budget.
fn check_response(r: &h3::message::Response, head: bool) -> bool {
    h3::message::check_response_b(r, head, true, vstd::prelude::Tracked::assume_new())
}
