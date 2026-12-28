# WIP: the byte factors lowered (cl-opencost), not yet module-checked

`git apply docs/wip/opencost-consts.patch` on the commit that adds this file. Lowers c_conn_call 0x4_0000 to 0x2_2000, c_h3s_byte 0x10_0000 to
0x6_C000, c_h3s_unit 0x80_0000 to 0x2E_0000, c_qs_byte 0x200_0000 to 0x97_0000, c_turn_byte 0x800_0000 to 0x99_0000, and the literals copied from
them. Left: scripts/dev.sh on the changed modules of quic, then quictls, then shell. Delete both files once it is applied.
