# cl-h3holes-echo: row rt4-rejected-echo (WIP)

The source so far is docs/areas/cl-h3holes-echo.wip.patch (git apply it; not landed because not all verified).

All source, critics, RCA and the row are in the patch. Verified on seed 0: quic/stop_code, quic/streams::hist only; the test passes.
Left: verify the other changed quic modules (streams, streams::recv, h3s_whyrun, h3s_fed, h3s_cut_off, api_spec::conn_vocab::critic), quictls/qsg::reads, shell/{master::sent, reads, critic::{asked, clauses, refusals}, critic}; cheap gates; cargo test.
