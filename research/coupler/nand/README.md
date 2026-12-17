# A two-tick NAND wire with a free eastern suffix

At the contact row the Canal has phase 2 through a station d.
Take d = 0 for the following coordinates. Pick location L = 28 or 29
for the second input. Sites 1 through 31, in low-bit-first order, are

```
0x44fc14be XOR ((1-a) << 30) XOR ((1-b) << (L-1)).
```

Thus site 31 holds **a** and site L holds the complement of **b**.
Every cell from 32 eastwards is unrestricted. The [gate](../../../Rule30/CouplerNand.lean)
first computes NAND on a single physical wire. That wire then controls
the packet sender.

| a | b | Site 29 at tick 2 | First 01 at the station | First missing heartbeat |
|---|---|---|---|---|
| 0 | 0 | 1 | 74 | 75 |
| 0 | 1 | 1 | 74 | 75 |
| 1 | 0 | 1 | 74 | 75 |
| 1 | 1 | 0 | never | never |

At tick 2, sites 1 through 28 read `0x018b50c7` on every branch.
On a high wire, **any** bits from site 30 east suffice for the
same packet at tick 74. On a low wire, sites 30 and 31 read 10.
The lock closes by tick 44, excluding later reports forever.
[The wire proof](../../../Rule30/CouplerNandWire.lean) also allows a diagnostic
copy of the quiet branch with site 29 set high at tick 2. It sends,
even if every cell farther east changes at that time.

The pulse at station d is the canonical 16-bit word `0x0adb`.
At d−41n its first arrival is at 74+129n. Its first missing heartbeat
is one tick later, detectable by comparing two readings of a single
column 13 ticks apart. These dates are relative to the contact row.

## A common veto after computation

For both tap choices, [41 more ticks](../../../Rule30/CouplerNandBridge.lean)
carry the computed wire to site 8. At tick 43 sites 1 through 12 are
`0x59c` on high and `0xf1c` on low. The first difference is site 8.
[Clamping only that site to zero](../../../Rule30/CouplerNandCut.lean) on a
diagnostic row gives an 11-cell lock one tick later in all cases.
The lock prevents a hit forever. With the clamp the lock word is
`0x5a7` on the former active branches and `0x1a7` on the unmodified
quiet branch.

## Verification

```sh
lake build Rule30.CouplerNandCut
python3 -m unittest discover -s tests -p test_coupler_nand.py
```

[The runner](coupler_nand.py) enumerates every two-bit extension
relevant to the two-tick wire. The tests replay sample tails with the
native runner and Python. The [kernel certificate](../../../Rule30/CouplerNandTable.lean)
uses both possible fresh eastern bits at each tick. It joins the existing
packet and closed-lock proofs.

## Scope

This simplifies the input conditions compared with [Duo](../../copper/duo/README.md)
and exposes an intermediate computed bit. The contact phase changes,
so the new sender does not directly replace that installation. A sender
on a general queue still has to reach the required configuration at
a command whose time is unknown when the program is encoded.
