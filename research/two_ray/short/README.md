# A stored program on a short Rule 30 input

The [first stored-program reader](../overview/README.md) uses phases of one
marker orbit. This version keeps only the part of the initial phase
needed to represent the program and the initial registers. It puts
`10` to the left of this part. Both tails are blank. The first cell
is occupied and its immediate right neighbor is empty.

[TwoRayShort](../../../Rule30/TwoRayShort.lean) proves the construction for
**every finite two-counter table, all natural inputs and all numbers
of steps**. An external observer chooses the dates. The evolution
it observes is ordinary Rule 30 without intervention.

[The post-test reader](../reply/README.md) also handles a single changed
answer and proves exact continuation from the resulting row.

## Reproduce the two-label example

```
lake build Rule30.TwoRaySeparate
python -m research two_ray_short
python -m research two_ray_short --axis Y
python -m unittest discover -s tests -p 'test_two_ray*.py'
```

Starting at (X,Y) = (1,1), label 0 decrements X and repeats on
nonzero, or branches to halt on zero. The header, two instructions,
PC and both lanes occupy 23 carry digits. The last digit is at
distance 55 from the right edge. The complete initial row is the
following **58 cells** at sites −43 through 14.

```
1000110011100010000010010000111001011110100101010111111111
```

| Tick | Label | X | Y | Physical answer 14 ticks later |
| ---: | ---: | ---: | ---: | --- |
| 0 | 0 | 1 | 1 | nonzero |
| 2,406,662 | 0 | 0 | 1 | zero |
| 3,346,270 | 1 | 0 | 1 | halted |

The earlier example used a complete phase of width 9,243,583. Here the
phase determines the initial bits once. The observer receives neither
the phase nor the table. Its clock uses the first match after each test.

## Why erasing most of the phase works

1. A cell at distance *d* below the moving right edge is driven only
   by itself and the two cells at distances *d*−1 and *d*−2. The
   retained prefix therefore evolves exactly as before. This includes
   the 14-tick selector and every initially occupied field.
2. [TwoRayField](../../../Rule30/TwoRayField.lean) discovers carry ray *i* as
   the rightmost change of the row after 2^*i* ticks in the moving
   frame. A finite bound on the left edge suffices for this search.
   The discovered addresses stay fixed at every later time.
3. The *new* orbit supplies any additional rays needed when the
   registers grow. Higher digits may be at entirely different sites.
   [TwoRaySurvey](../../../Rule30/TwoRaySurvey.lean) reads the embedded program,
   lanes and physical zero answer. The [step proof](../../../Rule30/TwoRayFieldStep.lean)
   finds the next valid record after 15 to 14+2^*n* ticks, where *n*
   is the number of bits in the successor record. A mismatch at digit
   *i* skips 2^*i* ticks without disturbing any previously matched digit.
4. `Field.extend` permits **any finite continuation** to the left of
   the final initial address. The initial two-cell prefix serves a
   separate purpose. After even one tick, the two leftmost cells of
   every finite nonempty row are both high. A row beginning with
   `10` cannot be a later such row. Rightmost differences persist at
   equal times. [TwoRaySeparate](../../../Rule30/TwoRaySeparate.lean) combines
   these facts with unique decoding. If two valid inputs ever coincide
   in the moving frame, the two times, tables and initial registers
   must all agree.

The one-label program that increments X forever starts from 32 cells
with both registers empty. The first newly required ray has distance
33, beyond the installed patch. It reaches X = 4 at tick 1,149,082.
Omitting the prefix gives the same source run but reaches that value
at tick 501,914. The test suite checks the first two growing steps by
independent single-tick evolution at every candidate time. Larger
examples use [bit-parallel columns](../overview/two_ray_columns.py), which take
exponential space in the number of digits.

The disjoint-orbit theorem removes the premise of the earlier
[shared-suffix obstruction](../overview/README.md#two-limits-on-detecting-halt).
A raw high bit still recurs between valid dates. The external reader
does unbounded work to distinguish the valid ones. A stationary
detector for arbitrary programs remains open.
