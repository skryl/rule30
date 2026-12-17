# A moving controller changes a fixed alarm

A Rule 30 row carries the [reversible four-bit program](../../compass/four/README.md)
to the east. Watch **site 1** on every tick. The first consecutive
zeros end at tick **15,976**. Changing just site 44 before starting
the run gives **silence forever**. Both versions execute key
`0x4111` every 512 ticks, indefinitely.

A separate causal check starts from the reporting row. At the fifth
return, either of two individual bits of the *computed* state can
suppress the report forever. Changing both restores a report at a
different time. The detector gets no phase, site changes or stop date.

## Two ordinary runs

At sites 1 through 38, print `0x24235fb173`, least significant bit
first. Beginning at site 39 print one of the following 54-bit words
in the same order. The western period from site 0 outward is
[Decade.ground 0](../../../Rule30/QuickDecade.lean), of length 155. The
remaining sites to the east are zero.

| Initial D at site 44 | Program and data | Fifth return DBAC | First 00 at site 1 |
| --- | --- | --- | --- |
| 0 | `0x1041231c433a97` | 1000 | 15,976 |
| 1 | `0x1041231c433ab7` | 0101 | Never |

Every 512 ticks the complete program returns 512 sites east of
its previous location. Both rows start with B, A and C high.
[Moving](../../../Rule30/CopperGuardHarborMoving.lean) proves the literal
input locations, continuing physical execution and the fifth
return on the reporting branch. [Result](../../../Rule30/CopperGuardHarborResult.lean)
proves the all-time detector law.

## The fifth return is causally active

At tick 2,560 in the D=0 run, the raw moving register is

| Cell | D | B | A | C |
| --- | --- | --- | --- | --- |
| Site | 2604 | 2603 | 2600 | 2599 |
| Bit | 1 | 0 | 0 | 0 |

For the diagnostic, keep all cells except D and B unchanged.
All four states below continue running the same moving program
indefinitely. The first 00 occurs exactly when the replacement
values of D and B differ.

| D | B | Change to that snapshot | First 00 | Certified permanent silence from |
| --- | --- | --- | --- | --- |
| 1 | 0 | None | 15,976 | — |
| 0 | 0 | Flip site 2604 | Never | 19,190 |
| 1 | 1 | Flip site 2603 | Never | 13,950 |
| 0 | 1 | Flip both | 13,816 | — |

All dates count from the original start. The [fork proof](../../../Rule30/CopperGuardHarborFork.lean)
identifies the changed cells exactly. The [alarm proof](../../../Rule30/CopperGuardHarborResult.lean)
includes the samples before the split.

**Scope.** XOR describes these four continuations of one computed
state. Three use a diagnostic edit. The ordinary D=1 run entered its
silent state by tick 150, long before its fifth return. Thus this
experiment does not establish a reader for arbitrary generated bits
on all programs. The fixed, continuously monitored receiver has no
programmed final launch. An unbounded family of successful late reads
is still needed.

## How the receiver decides

The statements here apply to any row with the same western boundary
and two high bits at sites 1 and 2. The eastern continuation can be
infinite and nonperiodic. Site 0 repeats `1111111110` forever.
At each tick `10k` let `v` be the five-bit integer at sites 1 through
5, low site first. The next ten samples of site 1, including the
current tick, follow this table.

| v | Site 1, earliest first | First 00 ending offset in the block |
| --- | --- | --- |
| 19 | 1010101010 | None |
| 3 | 1010100000 | 6 |
| 7, 11, 27 | 1010101000 | 8 |
| 15, 23, 31 | 1010000000 | 4 |

[Clock](../../../Rule30/CopperGuardHarborClock.lean) proves the four traces by
[preimage masks](../../../Rule30/CopperGuardHarbor.lean) that allow either
eastern bit at every tick. [Report](../../../Rule30/CopperGuardHarborReport.lean)
deduces an exact first-report criterion. The sensor stays silent if
and only if every block begins with 19.

A short positive witness of perpetual silence is available. Whenever
a block starts with the 31-bit word `0x635fb173` at sites 1 through 31
and **either site 32 or site 33 is high**, a second copy of the
clock at site 31 locks. From then on site 1 alternates forever.
[Seal](../../../Rule30/CopperGuardHarborSeal.lean) proves the claim independently
of the continuation. Each negative case above has a finite sequence
of misses leading into this absorbing state. A seal is sufficient.
The equivalence in Report does not require a seal.

## Verification

[Check](../../../Rule30/CopperGuardHarborCheck.lean) verifies finite sequences of
misses and their terminal conditions on the entire growing eastern
word. The [certificates](../../../Rule30/CopperGuardHarborCertificate.lean)
reduce in the Lean kernel.

```sh
lake build Rule30.CopperGuardHarborResult
python3 -m research copper_guard_harbor
python3 -m unittest discover -s tests -p test_copper_guard_harbor.py
```

The replay checks the full causal cones through 20,000 ticks using
the ordinary Rule 30 runner. It compares every ten-tick decision and
each 54-bit moving program with their reference calculations. The
infinite claims use the Lean invariants.
