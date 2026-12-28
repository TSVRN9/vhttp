# cl-h3holes-echo: row rt4-rejected-echo (WIP, row open on the branch)

**Done**, all in `cl-h3holes-echo.wip.patch`, not landed: the server answers STOP_SENDING(H3_REQUEST_REJECTED) with H3_REQUEST_CANCELLED (quic `stop_code`), `frame_ok` and the
critics to match, the RCA and the row. The changed quic modules were reported verified on seed 0.

**Left.** quictls and shell are not verified with it; no cargo test or gates on the final text.

**Next.** `git apply docs/areas/cl-h3holes-echo.wip.patch`, then `scripts/quick.sh` on quictls/qsg::reads and shell/{master::sent, reads, critic}, cargo test, the gates.
It and the unwritten patch both touch `quic::h3s_whyrun`'s area: apply and land this one first, then merge the other by hand if it does not apply.
