"""Untrusted, offline helper: writes an RSA key the verified loader (crates/loader/src/load) accepts.
Run: python3 -I scripts/rsa-keygen.py BITS > key.pem   (BITS 2048..4096; stdlib only)

The loader proves rsa_key_wf itself, primality included, so it needs a key whose primes carry Pratt certificates:
p - 1 and q - 1 fully factored into certified primes (Maurer-style construction: p = 2 k q1 q2 + 1 with q1, q2
recursively certified and k factored by trial division). `openssl genrsa` primes have p - 1 unfactorable, so such keys
cannot be certified. The output holds two PEM blocks: `PRIVATE KEY` (PKCS#8, RFC 5208, holding RFC 8017 A.1.2's
RSAPrivateKey) and `RSA KEY CERTIFICATE` (the DER in crates/loader/src/load/pratt.rs: kp, kq and the Pratt nodes).
Nothing here is trusted: the loader re-checks every node and every relation. `openssl req -x509 -key key.pem` reads the
PRIVATE KEY block and skips the other one."""
import base64, secrets, sys

E = 65537
SMALL = 1 << 32
MR_ROUNDS = 40


def is_probable_prime(n):
    if n < 2:
        return False
    for s in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % s == 0:
            return n == s
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for _ in range(MR_ROUNDS):
        a = secrets.randbelow(n - 3) + 2
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def trial_factor(m):
    f, d = {}, 2
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


nodes = {}  # prime -> (witness, {factor: exponent}); dict order is dependency order


def certify(q, f):
    """Records q's node with the factorization f of q - 1 (every odd factor already certified)."""
    if q in nodes:
        return
    a = 2
    while not (pow(a, q - 1, q) == 1 and all(pow(a, (q - 1) // r, q) != 1 for r in f)):
        a += 1
    nodes[q] = (a, f)


def certify_small(q):
    f = trial_factor(q - 1)
    for r in f:
        if r != 2:
            certify_small(r)
    certify(q, f)


def provable_prime(bits, lo=None, hi=None):
    """A certified prime of `bits` bits (in [lo, hi) when given)."""
    lo = lo if lo is not None else 1 << (bits - 1)
    hi = hi if hi is not None else 1 << bits
    if bits <= 32:
        while True:
            p = secrets.randbelow(hi - lo) + lo
            if is_probable_prime(p):
                certify_small(p)
                return p
    q1 = provable_prime(bits // 2)
    rest = bits - q1.bit_length() - 1
    qs = [q1, provable_prime(rest - 20)] if rest > 40 else [q1]
    base = 2
    for r in qs:
        base *= r
    klo, khi = -(-(lo - 1) // base), (hi - 1) // base
    while True:
        k = secrets.randbelow(khi - klo) + klo
        p = base * k + 1
        if lo <= p < hi and is_probable_prime(p):
            f = trial_factor(2 * k)
            for r in f:
                if r != 2:
                    certify_small(r)
            for r in qs:
                f[r] = f.get(r, 0) + 1
            certify(p, f)
            return p


def der_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def tlv(tag, content):
    return bytes([tag]) + der_len(len(content)) + content


def der_int(x):
    b = x.to_bytes(x.bit_length() // 8 + 1, "big")  # one extra octet keeps the sign bit clear
    while len(b) > 1 and b[0] == 0 and b[1] < 0x80:
        b = b[1:]
    return tlv(0x02, b)


def seq(*items):
    return tlv(0x30, b"".join(items))


def pem(label, der):
    body = base64.b64encode(der).decode()
    lines = [body[i:i + 64] for i in range(0, len(body), 64)]
    return f"-----BEGIN {label}-----\n" + "\n".join(lines) + f"\n-----END {label}-----\n"


def main():
    bits = int(sys.argv[1]) if len(sys.argv) > 1 else 2048
    assert 2048 <= bits <= 4096 and bits % 2 == 0
    half = bits // 2
    lo = 3 << (half - 2)  # p, q >= 1.5 * 2^(half - 1), so n has exactly `bits` bits
    while True:
        p = provable_prime(half, lo, 1 << half)
        q = provable_prime(half, lo, 1 << half)
        if p != q and (p - 1) % E and (q - 1) % E:
            break
    n = p * q
    assert n.bit_length() == bits
    lam = (p - 1) * (q - 1) // __import__("math").gcd(p - 1, q - 1)
    d = pow(E, -1, lam)
    kp, kq = (E * d - 1) // (p - 1), (E * d - 1) // (q - 1)
    rsa = seq(*(der_int(x) for x in (0, n, E, d, p, q, d % (p - 1), d % (q - 1), pow(q, -1, p))))
    pkcs8 = seq(der_int(0), seq(tlv(0x06, bytes.fromhex("2a864886f70d010101")), b"\x05\x00"), tlv(0x04, rsa))
    used = {}
    def need(x):  # the nodes p's and q's certificates reach, in dependency order
        if x == 2 or x in used:
            return
        for r in nodes[x][1]:
            need(r)
        used[x] = nodes[x]
    need(p)
    need(q)
    node_der = []
    for x, (a, f) in used.items():
        assert pow(a, x - 1, x) == 1
        facs = [seq(der_int(r), der_int(e), der_int((x - 1) // r)) for r, e in sorted(f.items())]
        node_der.append(seq(der_int(x), der_int(a), seq(*facs)))
    cert = seq(der_int(kp), der_int(kq), seq(*node_der))
    sys.stdout.write(pem("PRIVATE KEY", pkcs8) + pem("RSA KEY CERTIFICATE", cert))


if __name__ == "__main__":
    main()
