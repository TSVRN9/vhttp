# cl-holerec (WIP): recovery and waiting clauses of the master statement

State at the first save; nothing here is verified as a whole yet. Snapshots of each worker's tree, unverified:

| items | snapshot branch |
|---|---|
| 1, 2: persistent congestion judged at the Lost acts; "lost together" | wip/holerec-snap-pc |
| 6, 8: probe allowance ends at an ACK; open rows (pacing, 6.2.4) | wip/holerec-snap-probes |
| 3, 5: `on_way` after a late ACK; `unfunded` | wip/holerec-snap-onway |
| 4, 7: `due_at` of a challenge's expiry; `given_up` | wip/holerec-snap-due |

Left: finish and verify each item (seeds 0-4 of the modules changed), join them on phase-cl-holerec, merge
origin/phase-cl-holesends (its `burst` reads `probes`), cheap gates, `rfc-quantity` with `main` fetched.
