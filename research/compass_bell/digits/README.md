# A stationary alarm for repeated binary comparisons

Consider the cyclic rules empty, `010`, empty, `100`, `010`, `001`.
A one in phase 2 marks. On the tapes below, all original commands
are unmarked. The program repeatedly writes a new queue with two
smaller counts. It marks at the first unequal binary digit. Equal
counts regenerate forever, even after both counts reach zero.

A finite Rule 30 patch between two fixed periodic backgrounds
decides this **nonregular** family. Watch `01` at sites 0 and 1
on every tick. No clock or cursor is needed at the detector. In
one version even the two complete initial half-rows are prepared
independently. A second version has enough time for two ticks
per tag command and a sharper timing result when the unary parts
have equal lengths.

These are decidable, structured inputs to a fixed program. The
physical countdown compares lengths and carries a bit. It does
not maintain a separately readable copy of every generated queue.
The original [Bell](../overview/README.md) clock and upper rays play
no part in this installation. Arbitrary cyclic tag tables and a
general intrinsic halting signal remain open.

## Why the source needs fresh data

Write U for `100`, D for `010` and E for `001`. In a queue

```
U^a D U^b E
```

each triple begins in phase 0 or phase 3. Only phase 3 copies
U. Both phases copy D. If a and b have equal parity, E starts
at phase 3, copies itself and completes a pass with counts
floor(a/2) and floor(b/2). For odd a the second run begins in
phase 0 and for even a it begins in phase 3. Both give exactly
floor(b/2) in the equal-parity case. For unequal parity, E starts
at phase 0 and its last bit marks.

The actual initial tape has parameters h, m, n ≥ 0 and two bits
p, q. Each occurrence of a data bit z occupies the six sites
`000z00`. Put L = 2^h. The left half contains 2mL copies of
the data one, L copies of the data p, then `000010`. The right
half uses n, q and `000001` in the corresponding positions.
The first pass writes the displayed queue with

```
a = L(2m+p)
b = L(2n+q).
```

There are at least h more complete unmarked passes. At every
fixed h, even with p and q both fixed at zero, distinct left
halves can be distinguished by a common right half. Appending
the matching count makes exactly the other left half report.
This excludes every finite automaton on the original tape, as
well as every single finite Ring record-colour receiver in the
[regularity theorem](../../compass/ring_color/README.md).

## Two independent sides

Count the six-bit packets in each half before its terminator.
Divide each count by L, then take the integer quotient by two
to obtain m and n. The last data bits are p and q. In compact
mode use the [twelve-cell countdown](../../watch/far/README.md) with right
count d = 2m, left count r = 2n and opcode 6. The entire initial
row at sites ≤ 0 depends only on n. All sites ≥ 1 depend only
on m, p and q. A one-way summary of either half for the first
k counts needs at least k distinct values, even if the other
half is supplied in full.

The same comparison works with any common number c of extra
pairs. Use d = 2(c+m) and r = 2(c+n). Sites 33+12d and 34+12d
contain p and q. Changing those operands leaves every other
initial site unchanged. Two crossings compute their XOR. This
bit travels left through the blocks, flipping on each crossing.
The even count restores its original polarity.

| Condition | First 01 at sites 0 and 1 |
| --- | --- |
| m < n | 30d+60 |
| n < m | 30r+61 |
| m = n, p ≠ q | 30d+91 |
| m = n, p = q | Never |

## A synchronized comparison

In the second version choose

```
s = m+n
c = (4L−1)s + 3L + h + 2 − floor(s/2).
```

This depends only on the input size at fixed h. Every first
mark j satisfies j+48 ≤ 5N for N initial bits, and no alarm
can occur before 10N. This gives a `Simulation` relation with
two physical ticks per source command and a possible reporting
delay. The relation records both trajectories, with no external
computation in the detector.

When m = n and p ≠ q, the first mark j occurs at

```
j = (24L−6)s + 18L + 6h + 14.
```

Site 2 holds the XOR at tick 70+10j and the first 01 appears
one tick later. If p = q with those same lengths, site 2 is
low at that time and 01 never appears. For unequal m and n
the comparison uses exhaustion and the first two times in
the table. The ten-tick synchronization here covers matching
unary parts.

At any earlier checkpoint i with 6i+2 < j, site 4+12(d−2i)
holds the XOR at tick 60+60i. Changing that site alone in a
separate copy reverses whether the alarm ever fires.

## Replay

```sh
python3 -m research compass_bell_aperture_digits 4 2 2 10 --change 602
python3 -m research compass_bell_aperture_digits 4 2 2 00 --change 602
python3 -m research compass_bell_aperture_digits 2 1 4 00 --compact
python3 -m unittest discover -s tests -p test_compass_bell_aperture_digits.py
lake build Rule30.CompassBellApertureSplit
```

The first example consumes all 972 original bits, then visits
the following generated queues.

| First command | a | b |
| ---: | ---: | ---: |
| 972 | 80 | 64 |
| 1410 | 40 | 32 |
| 1632 | 20 | 16 |
| 1746 | 10 | 8 |
| 1806 | 5 | 4 |

Command 1838 marks. In the Rule 30 run, the first 01 occurs
at tick 18451. Switching site 124 at tick 18120 gives permanent
silence. On the second input the same switch changes permanent
silence to a report at 18451. The replay checks all intervening
ticks and the certified silent prefix on the negative runs.

## Lean proofs

Import `Rule30.CompassBellApertureSplit`. Names are under
`Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits`.

* [Halve](../../../Rule30/CompassBellApertureHalve.lean) proves `same`, `different`
  and `compare`. [Generation](../../../Rule30/CompassBellApertureGeneration.lean)
  proves `fresh`, `verdict` and the exact regenerated `divergent` mark.
  [Separate](../../../Rule30/CompassBellApertureSeparate.lean) proves nonregularity.
* [Compare](../../../Rule30/CompassBellApertureCompare.lean) gives the complete
  schedule, gate inputs and reversal. [Parse](../../../Rule30/CompassBellApertureParse.lean)
  proves `Physical.encoded` directly on the raw source words.
* [Synchronize](../../../Rule30/CompassBellApertureSynchronize.lean) proves
  `Physical.live`, `timed`, `silent` and `checkpoints`.
  [Pace](../../../Rule30/CompassBellAperturePace.lean) gives the size bounds
  and `Physical.simulation`. [Raw](../../../Rule30/CompassBellApertureRaw.lean)
  proves the delay formula, isolation and launch response.
  [Split](../../../Rule30/CompassBellApertureSplit.lean) proves `independent`,
  `decision` and the two one-way message bounds.
