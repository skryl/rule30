# Adjacent physical inputs for the Canal sender

A rank can lie immediately next to the preceding one.
[This gate](../../../Rule30/CouplerAdjacent.lean) puts two independently
variable inputs in consecutive cells while retaining the phase
and polarity of the [wider-spaced NAND gate](../nand/README.md).

Set the Canal to phase 2 through the station, here called site zero.
The next 32 cells in low-bit-first order are `0x7ecaf4da`.
Site 33 holds the complement of b. Site 34 holds a.
Every eastern continuation from site 35 onward is allowed.

| Inputs a b | First 01 and packet | First missed heartbeat |
|---|---|---|
| 00, 01, 10 | Tick 87 | Tick 88 |
| 11 | Never | Never |

Each positive branch launches the same canonical 16-bit packet.
The negative branch enters an 11-cell lock by tick 57.
The extra 13 ticks on the active routes preserve the packet phase.

The [certificate](../../../Rule30/CouplerAdjacentTable.lean) follows all
four input pairs. For active branches it includes both possible
values of site 35, then checks both choices for each fresh eastern
bit. All three paths eventually join the existing packet proof.
The quiet route joins the known permanent lock proof. This gives
a sender for an adjacent pair once the contact row is ready.
Reaching this arrangement from generated queue data is a separate
obligation.

```sh
lake build Rule30.CouplerAdjacent
python3 -m unittest discover -s tests -p test_coupler_adjacent.py
```

[The finite replay](coupler_adjacent.py) can regenerate the
certificate tables. Lean checks them independently.
