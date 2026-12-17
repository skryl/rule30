# Two short words on a moving Queue tap

A single installation works at every rank of an arbitrary cyclic tag
program. At each genuine visit one positive six-tick column and one
positive six-cell word detect a one at the head. The column stays at
one absolute site for its six ticks. The site depends on the visit.

**The launch history is essential.** On a nonhalting input the very same
words occur at arbitrarily late *candidate* final strobes. This rules out
simply arming the test at all such strobes. The result gives a scheduled
reading of a physical bit. A continuously enabled local halt signal
remains open.

Import `Rule30.CompassPerchReceiver` and open
`Rule30.Rotor.Front.Pair.Compass.Perch`. The following statements are
proved in Lean.

## A raw signal

Use right-moving coordinates so ray `r` at tick `t` is physical site
`r+t`. Let the background be the period-155 word of
`Watched.Control.ground 0`, read toward the left. Every two ticks
translate its phase by 29 in these coordinates. Neither of these two
patterns occurs anywhere in that background at any time.

* The column is `100100` at one absolute site over six ticks.
* The row is `001111` extending to the right from that site on the
  last tick.

Take a 632-cell interval of the background beginning on ray `r`. The
test looks for a column starting at site `r+u+5` at tick `u` and the
row starting there at tick `u+5`, for some `0 ≤ u ≤ 308`. All tested
cones fit in the interval. Complementing just its first bit forces both
patterns at the same intersection. The changed bit persists on ray
`r` because Rule 30 is left-permutive. At the first even tick giving
phase 44 relative to that ray, the next five ticks complete the signal.
The inverse of 29 modulo 155 is 139, so that tick is at most 308.
`Edge.exact` also proves the separate row-only and column-only readings.

## Attaching the signal to Queue

The calibration row `raw p w` keeps the program header, a literal
archive of `w` below the upper tap, and the background below that
archive. The input uses the ordinary Queue launch at address

```
j₀ = 3 · p.size · (w.length + 220).
```

This is a lower bound on the working address, with no deadline or
upper bound. It puts the entire test interval below the archive even
at the first visit. `encoded` proves an effective finite patch with a
fixed left wall and a blank right tail. Its construction uses the
initial launch only. The size can be enormous. Once installed the row
evolves by Rule 30 alone.

Write `P` for the panel period. At visit number `i`, address
`j = j₀ + 3i`, the strobe age of a nonempty or empty tape `v` is
`2^j · (body(v) + 1)` relative to the calibration. Advancing by
`3 · 2^j` strobes on **every** branch gives age

```
2^(j+1) · (body(v)/2 + 2).
```

The multiplier is odd exactly for a one at the head. At that age every
ray above tap `j+1` has reset. The tap itself differs from calibration
exactly for odd multiplier. Thus `literal` tests the two words without
an input-dependent polarity bit. `exact` characterizes a marked cyclic
tag computation by this test qualified with the genuine `Visit` relation
and the marked phase.

An earlier reading at `2^j` strobes after a visit has the opposite
polarity on tap `j+1`. If the head is one, tap `j+3` signals there.
The `abacus` and `drain` theorems use both readings for the respective
two-counter and marked cyclic tag compilers. Their only genuine final
one has tape `[true]`. Its starting age is `7 · 2^j`, its opening
is the empty launch `8 · 2^j`, and its delayed reading is at
`10 · 2^j`. These ages are multiplied by `P` to obtain ticks, then
the installed starting age is subtracted.

## What remains external

The observer must recognize successive visits including the pop,
append and return operations. It must track the phase, address and
time gaps and locate the moving tap. Neither the 308-tick window nor
the two six-bit words performs those operations. Occurrence anywhere
or at an arbitrary time has no such qualification.

* `spurious` gives both positive readings at arbitrarily late nominal
  singleton launches in the final phase on **every** input.
  `falsePositive` proves these are nongenuine on a nonhalting Drain
  instance.
* `bounded` covers even an arbitrary predicate of the entire future
  on every right-moving ray at or above a fixed cut `r`, at the delayed
  reading of marked-phase singleton candidates. Existence of a hit is
  equivalent to existence below `horizon p w r + p.size`. This is a
  decision procedure only when individual tests are effective.
* `rewind` and `restored` recover the period-155 wall on the zero-age
  calibration of any `Queue.Tower.Mount`. The actual physical read
  `incoming` and false reading `counterfeit` hold beyond a computable
  initial depth. `powerRail` proves the upper reset at sufficiently
  divisible ages on *any* splice. `blankRail` specializes to the actual
  installation at pure powers. A fixed **absolute** site travels to
  deeper rays and is outside this last obstruction.

## Finite replay

```sh
lake build Rule30.CompassPerchReceiver
python3 -m unittest discover -s tests -p test_compass_perch.py
python3 -m research compass_perch --replay
```

The executable checks both bit values for all 155 phases. Its small
orbit example uses a one-rule copy panel, address 6, no archive, and a
short guard verified directly for phase 44. This exercises the local
mechanism at feasible scale. It does not instantiate the very large
general installation. Each sampled window of the installed patch is
also checked against forward evolution from the calibration row.
No bits are edited during the runs.

| Input | Extra strobes | Tick | Absolute site | Column | Row |
| --- | ---: | ---: | ---: | --- | --- |
| 1 | 0 | 12288 | 12265 | 100100 | 001111 |
| 0 | 0 | 12288 | 12265 | 100101 | 101111 |
| 0 | 128 | 20480 | 20457 | 100100 | 001111 |

The final row of the table is a false hit at the nominal singleton age
on the zero input. Its real initial visit had a zero head.
