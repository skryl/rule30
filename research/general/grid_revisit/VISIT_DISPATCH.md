# A generated pulse controls a carry on the unbounded western count

Use the original [two-count input](VISIT.md) with phase 3 and data bit 1.
The eastern countdown advances the western encoding on the same Rule 30
orbit. A pair of residue classes makes the western register itself produce
a 17-ray arithmetic launcher. Its argument selects whether to increment
the next two binary digits. The western suffix still determines the
entire incoming count after this operation.

## Reproduce the carry

```sh
python -m research.general.grid_revisit.grid_revisit_visit_dispatch --east 5 --west 10545
python -m research.general.grid_revisit.grid_revisit_visit_dispatch --east 5 --west 8442
python -m research.general.grid_revisit.grid_revisit_visit_dispatch --east 5 --west 10545 --flip
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_dispatch.py
```

The first two runs start with independent finite patches on blank tails.
The second uses the same quotient 1 with the other selector. The third
deliberately changes one computed cell as a causal test.

| West a | Selector s | Incoming k mod 4 | Output | Retained sum, low 15 bits |
|---|---|---|---|---|
| 10545 | 0 | 1 | 2 | 10567 |
| 8442 | 1 | 1 | 1 | 8464 |
| 10545, trial | 0 before intervention | 1 | 0 | outside the unedited theorem |

The runner uses the packed native backend when available. Use `--trim`
for the exact prefix through ray n+35. It omits all further western rays
and is sufficient to test the control and the first 15 bits of the sum.
For more digits omit `--trim` and pass `--digits` with a larger precision.
The simulation runs forward on the supplied row with no updates from
the decoder.

## Geometry and arithmetic

Let `i` and `a` be the two incoming counts, `A = a + 17 + i`,
`n = 308 + 20i`, and `T = 204 + 12i`. The construction applies when

- `A = 8192k + 2375`, giving selector s = 0 and target `v = k + 1`
- `A = 8192k + 272`, giving selector s = 1 and target `v = k`

These hypotheses allow unbounded k and arbitrary decompositions of
`A − 17` into the two nonnegative operands. No separate selector is loaded.
Each observation below gives a physical cell at `site = tick − ray`.

| Tick | Ray | Meaning |
|---|---|---|
| T + 10 | n + 13 | Argument s |
| T + 10 | n + 14 through n + 30 | Common word 0x1b53e in increasing ray order, low bit first |
| T + 14 | boundary n + 31 | Launch of the corresponding U15 marker |
| T + 20 | n + 31 | Enable 1 − s |
| T + 20 | n + 33 | Low bit b of k |
| T + 20 | n + 34 | Complement of bit 0 of v |
| T + 21 | n + 35 | Bit 1 of k |
| T + 22 | n + 35 | Complement of bit 1 of v |
| T + 23 | n + 35 | Bit 1 of v |
| T + 23 | n + 31 | Argument s again |

The effective incoming trits at n+31 from T+10 onward are
`2020 01220 s 212`. The first four start the [U15 arithmetic
interface](../../../Rule30/BobbinRelayRailTwentyThreeParallelSocket.lean).
At T+21, rays n+33 and n+34 hold `!b` and `s AND b`. The Rule 30 update
at n+35 therefore combines its current bit with the complement of the
carry `(!s) AND b`. One more tick gives the direct high output.

When s = 0, changing just the argument at T+10 preserves both incoming
operand reads and reverses the high result for every k. This diagnostic
tests a specific causal dependency. The trial begins from the unedited
row and intervenes only after the argument is sampled.

## What remains stored

The suffix from n+31 at T+23 suffices to recover A to any requested
precision. Its first cell gives s. Invert the known 13-trit response,
prepend the 31 low cells fixed by s, and use the usual binary decoder
with the first ten exit trits. The original k can therefore be recovered
even when the carry changes the two output digits. This recovery is
an external readout. The argument, marker and carry are physical.

This is a conditional arithmetic result for two specified residue
classes. It gives two output digits at separate times. It leaves open
a full unbounded in-place increment, a reusable next instruction on
the resulting encoding, and a universal machine.

## Proofs

- [Lane](../../../Rule30/GridRevisitVisitDispatchLane.lean) verifies the
  independent packed lanes. Each has 36 data bits and four guard bits.
- [Check](../../../Rule30/GridRevisitVisitDispatchCheck.lean) verifies
  the 32,768-pulse return on the first 36 rays via 512 lanes advancing
  64 pulses each. The Python test regenerates the literal lane table.
- [Dispatch](../../../Rule30/GridRevisitVisitDispatch.lean) proves the
  common launcher and actual U15 marker from the finite two-count input.
- [Carry](../../../Rule30/GridRevisitVisitDispatchCarry.lean) proves the
  gate truth table and arithmetic.
- [Keep](../../../Rule30/GridRevisitVisitDispatchKeep.lean) proves the
  suffix decoder and unbounded quotient recovery.
- [Physical](../../../Rule30/GridRevisitVisitDispatchPhysical.lean) gives
  the observation coordinates and the single-cell intervention.
