#!/usr/bin/env python3
"""h3-load.py HOST PORT CONNECTIONS REQUESTS WORKERS: an HTTP/3 load test with aioquic (pip install aioquic; 1.x).

Opens CONNECTIONS connections, WORKERS at a time, sends REQUESTS GET requests on each, and compares every response with
the first one. Prints one line; exits 1 when a request failed or a response differed. scripts/static-interop.sh runs it."""
import asyncio, ssl, sys, time
from aioquic.asyncio.client import connect
from aioquic.asyncio.protocol import QuicConnectionProtocol
from aioquic.h3.connection import H3_ALPN, H3Connection
from aioquic.h3.events import DataReceived, HeadersReceived
from aioquic.quic.configuration import QuicConfiguration


class Client(QuicConnectionProtocol):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.h3 = H3Connection(self._quic)
        self.res = {}

    def quic_event_received(self, ev):
        for e in self.h3.handle_event(ev):
            if isinstance(e, (HeadersReceived, DataReceived)) and e.stream_id in self.res:
                st, body, fut = self.res[e.stream_id]
                if isinstance(e, HeadersReceived):
                    st = dict(e.headers).get(b":status", st)
                else:
                    body += e.data
                self.res[e.stream_id] = (st, body, fut)
                if e.stream_ended and not fut.done():
                    fut.set_result((st, body))

    async def get(self, host):
        sid = self._quic.get_next_available_stream_id()
        fut = asyncio.get_running_loop().create_future()
        self.res[sid] = (None, b"", fut)
        self.h3.send_headers(sid, [(b":method", b"GET"), (b":scheme", b"https"), (b":authority", host.encode()), (b":path", b"/")], end_stream=True)
        self.transmit()
        r = await asyncio.wait_for(fut, 20)
        del self.res[sid]
        return r


async def main(host, port, conns, reqs, workers):
    ok, bad, first, left = 0, 0, None, conns
    t0 = time.monotonic()

    async def worker():
        nonlocal ok, bad, first, left
        while left > 0:
            left -= 1
            done = 0
            try:
                cfg = QuicConfiguration(is_client=True, alpn_protocols=H3_ALPN, verify_mode=ssl.CERT_NONE, server_name="localhost")
                async with connect(host, port, configuration=cfg, create_protocol=Client) as c:
                    for _ in range(reqs):
                        r = await c.get("localhost")
                        first = first or r
                        assert r == first and r[0] == b"200", r
                        done += 1
            except (Exception, asyncio.CancelledError) as e:
                print("h3-load:", type(e).__name__, e, file=sys.stderr)
            ok += done
            bad += reqs - done

    await asyncio.gather(*(worker() for _ in range(workers)))
    dt = time.monotonic() - t0
    print(f"h3-load: {ok} ok, {bad} failed, {conns} connections, {dt:.1f} s, {ok / dt:.0f} requests/s, body {len(first[1]) if first else 0} bytes")
    return 0 if bad == 0 and ok > 0 else 1


sys.exit(asyncio.run(main(sys.argv[1], *(int(x) for x in sys.argv[2:6]))))
