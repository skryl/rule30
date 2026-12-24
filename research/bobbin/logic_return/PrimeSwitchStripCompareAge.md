# A two-cell nonzero test on a growing register

A finite Rule 30 row between two blank tails generates a different word
on every tick. One fixed two-cell reader tests whether a stored word
has age zero. Every positive age eventually changes a physical gate.
There is no uniform upper bound on the time of that first change.

## Encoding and update

[Age.increment, westEdge, blank and unique](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareAge.lean)
use a frame moving east by one site per tick. At age zero the eight
sites from −10 to −3 spell `11001000`. Sites to the west and all sites
above 54 are blank. Two choices of eastern data are useful.

* `literal S` puts one bit at −2 and blanks above it.
* `timer S` uses the complete row after 35 ticks of the
  [comparison launch](PrimeSwitchStripCompareLaunch.md).

At age n the leftmost one is at −10−2n. The portion above 54 remains
blank. Running m further ticks and translating the origin east by m
gives exactly age n+m, including the newly generated cells.

## Passive read and physical write

Once a read begins, use sites −3−t and −4−t on tick t, relative to the
origin at the start of the read. Call the bits D and B. At age zero D
stays low and B alternates from zero. A parity bit and the current
pair suffice to detect the first departure. Nothing changes the row.

[Age.arrival, timely and hit_iff](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareAgeRead.lean)
prove that positive age is equivalent to eventual departure. Number
the cells westward from −3 starting at zero. If the first difference
from the starting word is at index j, it reaches the pair on tick
⌊j/2⌋, no later than n+3. This follows from left permutativity.
[Age.delayed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareAgeDepth.lean)
shows that for any b the age 2^(60+2b) still agrees through tick b.
The reader gives positive evidence of nonzero. Silence at a finite
time cannot certify zero uniformly.

R and H denote the two sites immediately east of D. The updates at
the old D and R sites are
`B XOR (D OR R)` and `D XOR (R OR H)`.
[Age.alignedAction](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareAgeGate.lean)
compares a positive age with a zero-age run when the eastern portion
has returned. At the first departure either D stays low and B changes,
inverting the first output, or D rises, replacing that output by NOT B
and inverting the second output. These are actual Rule 30 writes.

## Repeated ages

For the literal inputs every age is aligned. For the timer input a
sufficient sampling interval is 2^57 ticks. This is a bound from the
right-tail period theorem. No minimality is claimed.
[Age.odd, twice and quadruple](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareAgeTwice.lean)
show that for aligned ages the first differing index is constant on
odd multiples and strictly increases on doubling. Quadrupling
strictly increases the arrival time.

| Literal S=0 | Age 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First differing index | 4 | 6 | 7 | 9 | 10 | 12 | 18 | 19 |
| First departure tick | 2 | 3 | 3 | 4 | 5 | 6 | 9 | 9 |

The table is a finite native replay. The Lean results apply at all ages.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_age --max-power 12
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_age
```

The register increments unconditionally. The user of the test still
chooses the starting age and read origin. There is no decrement,
autonomous return to the eastern timer, or general simulation theorem.
