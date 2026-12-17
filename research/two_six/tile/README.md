# A seven-tick Rule 30 register update

For **any** two-counter program, one finite Rule 30 row supplies both
zero tests and every candidate new register value. The starting row
depends only on the old operand. The instruction and its targets are
external. No initial site contains a preselected answer.

The [base-six representation](../overview/README.md) packs the current registers
as N = 2^X · 3^Y. Give the row n base-six digits, low digit first. It
takes 45(n + 4) sites between blank tails. Output uses n + 1 digits.
All five results appear simultaneously at tick 7, for arbitrary n.

## A physical digit

In each 15-site tile the input is an ordinary binary digit in 0…5
with weights 1, 2, 4 at local sites 9, 2, 0. All other sites are
fixed by the template. The template number gives the bit at site j
by bit j, counting from the low bit. Each of three lanes starts with
the same digits. Inside a lane the anchor of digit i is at −15i from
the origin. The origin of the first lane is 0. Consecutive origins
are separated by 15(n + 4) sites.

| Lane | Template | Result at tick 7 | Sites with weights 1, 2, 4 from the anchor |
| --- | ---: | --- | --- |
| 0 | 29736 | 2N | 19, 7, 6 |
| 0 | 29736 | ⌊N/3⌋ | 4, −8, −9 |
| 1 | 2322 | 3N | 16, 14, 15 |
| 1 | 2322 | ⌊N/2⌋ | 1, −1, 0 |
| 2 | 5168 | N | 6, 2, 3 |

The first lane computes the positivity of X at tick 1, site 10, and
of Y at tick 6, site 5. A successful decrement selects the appropriate
division lane. A zero answer selects lane 2 and the zero target.
Increments and halt need no answer. A low Y or X leaves no ambiguity
between a truncated quotient and a failed decrement.

## Why it composes across space

The first template sends a digit d to a bit ⌊d/3⌋ and a trit d mod 3.
The bit is at +4 and the trit has binary weights 1 and 2 at +7 and +6.
Taking the bit one digit lower than the trit gives the digits of 2N.
Pairing the same outputs one tile farther left gives ⌊N/3⌋.

The second template combines the low bit of digit d and the upper two
bits of the next lower digit a. The three result cells give
3(d mod 2) + ⌊a/2⌋. This is a digit of 3N or, one tile farther left,
a digit of ⌊N/2⌋. The [local proofs](../../../Rule30/TwoSixTile.lean) check
the finite truth tables and [combine neighboring digits](../../../Rule30/TwoSixTileGate.lean).
The light cones tolerate arbitrary material outside their proven
windows. Hence a single [parallel update](../../../Rule30/TwoSixTileRow.lean)
works even on an infinite base-six word.

For a finite row the extra tiles hold zero digits. One goes below
digit 0, the other three beyond the most significant digit. This
leaves a full cone for the new high digit, even at its leftmost tap.
[The panel theorem](../../../Rule30/TwoSixTilePanel.lean) proves isolation
between the three lanes.

## What still needs a physical implementation

The [eight-tick circuit](../cell/README.md) now selects one complete
result on the row using separate copies of the condition. It still
requires a fresh installation between instructions.

[Tile.exact](../../../Rule30/TwoSixTileStep.lean) proves that selecting the
lane and reading those raw cells gives precisely the next finite
record. Tile.rounds and Tile.equivalent iterate with **external
reinstallation**. The controller must take the new label, copy the
selected cells into three fresh lanes, and start another seven ticks.
A single installation does not yet restore its own templates or
provide a stationary halt detector.

## Reproduce

```sh
python3 -m research two_six_tile 2 1
python3 -m unittest discover -s tests -p 'test_two_six*.py'
lake build Rule30.TwoSixTileStep
```

This starts with 12 in four digits (0,2,0,0). Both positivity cells
are high. At tick 7 the five decoded numbers in table order are
24, 4, 36, 6 and 12. [The independent replay](two_six_tile.py)
evolves the whole row, discarding one site from each edge each tick.
[Tests](../../../tests/python/two_six/test_two_six_tile.py) compare all 216 three-digit
inputs in every mode, check growing and empty words, and compare
the packed update with the scalar rule. The [cross-check](../../../tests/crosscheck.py)
compares all 360 input sites and all 25 output digits of the example
against Lean.
