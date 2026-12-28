# cl-h3holes-echo: row rt4-rejected-echo (WIP)

The source so far is docs/areas/cl-h3holes-echo.wip.patch (git apply it; not landed because not all verified).

Done: quic::stop_code (stop_code, stop_told) used by streams::recv, hist, mod, h3s_cut_off, h3s_fed, h3s_whyrun; test h3_server_g::rejected_not_echoed failed first and passes;
master::frame_ok by stop_answered. Verified on seed 0: quic/stop_code, quic/streams::hist only.
Left: verify the other changed quic modules, quictls/qsg::reads, shell/{master::sent, reads, critic}; critic::asked lemma to _rejects; RCA; close the row; cheap gates.
