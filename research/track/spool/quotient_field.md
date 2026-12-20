# A program bit meets unbounded changing storage

One ordinary Rule 30 row runs the [paired division program](quotient.md)
and sends its decision into a periodic field. A first pass reaches
**every address** in the field. On later passes an unbounded sequence
of addresses exposes changing operands. Each displays an operand at
one cell, then its XOR with the computed bit at another cell farther
east on the same ray. A one-cell change to that result changes every
subsequent operand at this address and a write on the next ray.

[Divide.machine](../../../Rule30/TrackSpoolQuotientFieldLink.lean)
proves the two raw arrays and the field together. For population
`2^X × 3^Y` the controller attempts two decrements of X. Its bit is
one exactly when X starts at zero or one. This version sends the
decision into the field **in place of the stationary detector**.
Following the rays and their clocks is an external observation.

A [second schedule](quotient_chain.md) on this same board gives an
infinite chain of conditional gates. Each result becomes the following
low operand. Its observed data repeat after 2,388 gates.

## What changes in one run

For a fixed address in the sequence, each visit gives these physical
cell values. All later visits use the same spacetime shift.

| Visit | Operand | Output if both decrements succeed | Output if either fails |
|---|---|---|---|
| 0 | 0 | 0 | 1 |
| 1 | 1 | 1 | 0 |
| 2 | 0 | 0 | 1 |
| 3 | 1 | 1 | 0 |

The [recurrence](../../../Rule30/TrackSpoolQuotientFieldEdit.lean) is
`next operand = output XOR (NOT decision)`. The operand alternates
in every unedited run. Flipping the operand flips the output, and
flipping the output flips the next operand. The latter edit changes a
neighboring ray at one of two consecutive ticks. Each intervention
tests one site on a separate copy. The operating row receives no edits.

The controller supplies the same decision on every sweep. The storage
sequence has no demonstrated way to choose another division or feed the
updated arrays back into the controller. The mechanism therefore gives
a reusable local dependency and two source steps. Universality remains
open.

## The concrete layout

The [board](../../../Rule30/TrackSpoolQuotientField.lean) starts an
Octave eight-state register at site 0. After N operations and one
probe plate, the train begins at time `T = 3552N + 897` and physical
site `J = −1224N − 297`. The western exterior is a fixed 40,596-cell
periodic word for all N and all command choices. The eastern exterior
is zero. No copy of the input is embedded in the repeating train stock.

The two arrivals differ by eight ticks. Both run on identical pairs of
1,194-cell plates. After 1,776 ticks the train has moved 612 sites west.
In coordinates `r = physical site − time`, the motion is 2,388 rays west.
The first block consists of addresses `d = 0…2387`, with ray
`r = −4776N − 1195 − d`. The local index `i = 2387 − (d mod 2388)`
increases eastward. Block k starts at `T + 1776k`.

| Local index i | Operand clock | XOR clock | Neighbor clear |
|---|---|---|---|
| 2387 | 2 | 9 | 12 |
| 1567 | 1 | 604 | 605 |
| 1194 | 0 | 879 | 880 |
| 1193 | 1 | 881 | 890 |
| 519 | 1 | 1391 | 1392 |
| 0 | 0 | 1776 | 1778 |

These clocks count ticks from the start of the block. At time t the
ray's site is `r + t`. The neighbor is the next site east. The
[clock proof](../../../Rule30/TrackSpoolQuotientFieldClock.lean)
and [operand proof](../../../Rule30/TrackSpoolQuotientFieldOperand.lean)
cover all 2,388 indices under arbitrary eastern continuations.

## Why there are always new addresses

Let `L = 4776N + 1194`. In the moving frame the whole region at
`r ≥ −L` restores after a delay `P = 1776 × 2^(305+L)`. The bound is
deliberately large. At a delay `P × 2^h` the train advances a power of
two blocks. The stock phase changes by 26 per block modulo 34.
A power of two is never divisible by 17, so the new western frontier
differs from the old stock in one of its first eight cells.

[Field.rays](../../../Rule30/TrackSpoolQuotientFieldRays.lean)
selects the rightmost changed ray by a bounded scan. Rule 30 preserves
that disagreement forever, while every ray farther east agrees.
Doubling the delay cancels this disagreement and selects a strictly
farther-west address. The proof supplies infinitely many distinct
addresses. On visits separated by this address's delay, the same raw
cell on its ray toggles at every phase, and the full eastern context
repeats. Thus the ordinary first-pass low becomes the operand and the
first-pass decision becomes its XOR with that operand.
[Field.stream](../../../Rule30/TrackSpoolQuotientFieldRound.lean)
proves the three clocks on each return.

The depth-dependent address selection is still work done by an
observer. The intervention on a generated survivor has a separate,
input-independent schedule. On the eight-marker example, removing
slot 15 clears the later paired high and changes the decision to one.
[Divide.cause](../../../Rule30/TrackSpoolQuotientFieldBroadcast.lean)
proves that this same single edit changes the signal at every address
on infinitely many common reset visits. Those clocks depend only on
program length, address and visit. They can skip intervening visits.

## Reproduce

```sh
lake build Rule30.TrackSpoolQuotientFieldBroadcast
python -m unittest tests.python.track.test_track_spool_quotient_field
```

The test replays the two local histories and every single-cell neighbor
diagnostic. It also regenerates the [certificate](../../../Rule30/TrackSpoolQuotientFieldCheck.lean)
checked by the Lean kernel. The large return times are handled by the
recurrence proof. The test does not simulate those delays directly.
