# What a Queue detector can see at speed one

There is a sharp distinction between the moving ray r and fixed
physical site 0. At tick t the former is site t+r. The latter reads
ray −t, reaching progressively deeper initial information.

For every marked program on [ordinary Queue](../overview/README.md), and
also for its [Siren](../../compass/siren/README.md) compilation, the following
hold.

* Any observer confined to sites at or east of t−K fails on some
  pair of inputs, for every fixed K. This holds even if it sees the
  entire history of every site in that region.
* A periodic test of the whole current moving row also fails. This
  still holds if the test is given the entire eastern history above,
  the input length and the first K input bits. It may use an arbitrary
  predicate at each clock phase.
* A single fixed **physical** site does suffice to read the initial
  tape, with two samples per symbol and a prefix-dependent calibration.
  There is a sharp earliest disagreement time for each symbol.
* That same stationary column and the fixed program determine every
  [generated wake](../../compass/siren_wake/README.md). A reading at crossing depth
  d is already determined by the samples through tick d+2, no matter
  how late the crossing occurs.

Reconstruction and the visit interpreter require growing external
memory. The positive result is a reduction of the observation
interface to one cell. It leaves open a fixed physical alarm for
arbitrary inputs.

## Why periodic sampling fails

Fix a clock modulus M>0 and a lower moving ray −K. Write B for the
Queue body, and E for the packing of input symbols, either ordinary
or Siren. Consider the sequence

```
D(n) = B(E(1ⁿ)) − B(E(0ⁿ)).
```

Choose indices a<b, both at least K and congruent to the marked
phase modulo the program size, with D(a)=D(b) modulo M. Such a
pair exists among the first M+1 eligible indices. The inputs

```
u = 0ᵇ
v = 0ᵃ 1ᵇ⁻ᵃ
```

have equal length and agree through K input bits. The first drains
without a mark. The second reaches the marked phase on its first
one, since the preceding zeros append nothing. The body difference
is D(b)−D(a), positive and divisible by M. It is also divisible by
2ᴷ since the common prefix shifts the differing suffix by at least
3K binary places. The argument applies to every fixed-width
concatenative packing with B(E(1)) greater than B(E(0)).

On the unmodified Queue the quiet moving row becomes exactly the
marked moving row after P times that body difference. The delay is
a multiple of M. All rays at or east of −K already agree at time 0
by the tap-period theorem. They remain equal at every tick, since
each ray depends only on itself and the two higher rays. Any
phase-sensitive whole-row event on the marked history therefore
also occurs on the quiet history.

This excludes a fixed ray, periodic offsets from a fixed ray and
any trajectory staying at or east of t−K, even with a nonperiodic
schedule for that trajectory. It does not exclude a scan that
keeps track of unboundedly deep rays, a position depending on
unbounded absolute time on the whole moving row, or an edited
encoding. In particular [Refrain](../../watch_head_canal/refrain/README.md)
uses a fixed site on a prepared Binary clock, outside these
hypotheses.

## A stationary serial input

For tap j let T(j) be minus its ray. This is positive, strictly
increasing and below 2P·2ʲ. Compare the column at site 0 with the
column for the already read prefix u treated as a complete tape.
Only the program and that prefix are needed to construct the
reference.

| Tick | If the two bits differ |
|---|---|
| T(3 length(u)+1) | The next bit is 1 |
| T(3 length(u)+2) | The next bit is 0, provided the first test agreed |

If both tests agree, the tape has ended. For Siren, use the packed
prefix E(u) in both formulas. The index contribution per source bit
is then 12.

These times are sharp. A following 1 changes the initial row first
at the first indicated tap, a following 0 at the second. In each
case all higher initial rays agree with the reference. A rightmost
difference persists on its moving ray for all time. Site 0 consequently
agrees with the reference at every earlier tick and differs exactly
at the indicated tick. This also distinguishes a last input zero
from the end without being told the tape length.

## From the column to later physical decisions

The fixed program determines the whole initial region strictly
right of site 0. Sample 0 gives site 0 itself. Suppose samples
through time n have filled the initial row down to −n. Set the next
unknown site provisionally to zero and compute the predicted
site-0 bit at time n+1. Its XOR with the actual bit is precisely the
missing initial bit at −n−1. Sites still farther left cannot reach
this measurement. This recovers every requested initial suffix
from a finite prefix of one column.

For any later date, a sample on ray r needs only samples through
max(0,−r). For an outgoing wake crossing the ray is −2−d. Thus
the first d+3 column samples predict that crossing for any launch
date. Reconstructing the needed rays and applying the wake
interpreter gives the one-column theorems for marked detection
and arbitrarily late trains. The computations may be much more
expensive than obtaining the column. They are performed outside
Rule 30.

For every genuine positive signal an initial intervention just on
the second-bit crossing ray leaves all earlier column readings
unchanged. It changes the bit at the predicted time and disables
that physical signal at the original launch date. The altered
deeper queue need not be legal. This statement concerns the
specified date, not every future signal.

## Replay

Use the genuine one-rule Queue with appendant 0110 and input 1.
Compare it with an initial edit at site −45. The site-0 traces
first disagree at tick 45. Using just ticks 0 through 53 of each
trace and the fixed program right half recovers the following
measurements.

| Launch tick | Ordinary wake | Edited wake |
|---:|---|---|
| 0 | no | no |
| 651,198,464 | no | no |
| 651,984,896 | yes | no |

Both launch lists were found by the observer. No query inspected a
ray below −53. The bit at tick 670,859,286, site 670,859,241,
changed from 1 to 0. This is the same crossing as the live edit in
[Wake](../../compass/siren_wake/README.md), here controlled by the initial bit
on ray −45. The single edit does not preserve arbitrary lower
tape data. The equality of the first three launch dates on this
example was checked independently on both histories.

```sh
c++ -O3 -std=c++17 native/compass_siren_wake.cpp -o /tmp/siren-wake
python3 -m research compass_queue_diagonal --runner /tmp/siren-wake
python3 -m unittest discover -s tests -p test_compass_queue_diagonal.py
lake build Rule30.CompassQueueDiagonalEdit
```

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal`.

* [Pair](../../../Rule30/CompassQueueDiagonalPair.lean) constructs the inputs.
  [Diagonal](../../../Rule30/CompassQueueDiagonal.lean) proves `shadow`,
  `noEastern`, `noPath`, `noPeriodic`, `plain` and `flags`.
* [Serial](../../../Rule30/CompassQueueDiagonalSerial.lean) proves `sharp`,
  `decoded`, `stop` and `packed`.
* [Column](../../../Rule30/CompassQueueDiagonalColumn.lean) proves `filled`,
  `west`, `hears` and `trains`.
* [Edit](../../../Rule30/CompassQueueDiagonalEdit.lean) proves `switched` and
  `generated`.
