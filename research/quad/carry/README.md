# One detector result reaches the next controller

At each report check of the [parity machine](../parity/README.md), call
the result p. The next check occurs 272 ticks later. Two physical
inputs of the next controller are exact copies of the earlier result,
one inverted.

| Ticks after the earlier check | Site | Value |
| ---: | ---: | --- |
| 0 | 1 | p |
| 240 | 3 | 1 − p |
| 241 | 1 | p |
| 272 | 1 | Next result y |

The two copies carry p for either value of the earlier detector.
Replacing only the earlier result sets both copies, with no further
edits. At every step up to the first report, one of these inputs
directly controls the next detector. In a comparison starting at the
input, changing just that site reverses the next detector and sends
the opposite bit around its return loop.

## When does the link work?

If the next detector reports, changing just site 1 at tick 241
suppresses the report. This holds for both values of p. If p and
y are both zero, changing just site 3 at tick 240 forces a report.
Thus there is a link on every transition out of a silent reading
and on every transition into a positive reading. This includes at
least one in every pair of consecutive transitions.

On every transition out of a silent reading, set the two inputs
at ticks 240 and 241 to arbitrary bits a and b in a separate copy.
The new result equals

```text
(NOT b) AND ((NOT a) OR y)
```

The controller is restored after either outcome. When both original
readings are silent this is NOR of a and b. In the ordinary row a and
b are the complementary copies of p. Neither is replaced.

## Increasing addresses

The same links hold between successive translated detectors,
including arbitrarily distant ones, on one unmodified orbit. Choose
r at least 8 with the original row blank beyond it. At visit n,
observe the detector after translating it by

```text
D(n) = 2 ^ (r + 272 n + 514)
```

in both space and time. Its value agrees with the stationary detector.
The next pair of inputs at the new location is found 32 and 31 ticks
before the next translated reading. Replacing the earlier translated
answer alone sets both of these inputs. On the qualifying transitions,
changing one input alone reverses the next translated answer.

These are separate tests. They establish that a physical answer sets
a later input and that this input can reverse the next answer. The
proof leaves open whether the other effects of altering the earlier
answer can cancel the difference in the later answer.

## A sustained comparison

There is a diagnostic that starts with one flipped result and
reverses every subsequent detector at the original location. It
uses external restorations. In each round, it copies only ordinary
values at one tick. This table gives the entire schedule.

| Earlier p | Later y | Tick | Sites restored |
| --- | --- | ---: | --- |
| Either | 1 | 241 | 2 through 13 |
| 0 | 0 | 240 | 2 and 4 through 17 |
| 1 | 0 | 240 | 3 |

The intervention never touches site 1, the left controller or the
detector at its reading time. The first change continues to travel
right at unit speed, with every site farther right identical to the
ordinary row. Applying the same restorations to the ordinary row
leaves its orbit intact.

## Replay and proofs

Run `python3 -m research quad_carry --word 1 --rounds 10` or
`python3 -m research quad_carry --check`. The program follows packed physical
rows, checks the two controls and their truth table, and runs the
sustained comparison separately. The large translated delays are
proved in Lean.

Import `Rule30.Quad.CarryRoute`. Names below are relative to
`Rule30.Quad.Carry`.

| Result | Theorems |
| --- | --- |
| Copies and gate formula | `transmitted`, `set`, `nextGate`, `nor` |
| Consecutive transitions | `positiveLink`, `negativeLink`, `uninterrupted`, `consecutive` |
| Sparse restorations | `masked`, `preserve`, `inversion`, `fixedReports` |
| Growing sites | `Rise.answer`, `Rise.receiver`, `Rise.inputs`, `Rise.recurrent`, `Rise.allBefore` |
