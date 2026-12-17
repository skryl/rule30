# A growing word steers its own return

Rule 30 reads a seven-bit condition, rewrites a whole word, advances
its head one site and repeats. A match sends the head back toward a
station. Its arrival is observable at two fixed cells. The input can
have any finite length. It supplies no turn time or running-time bound.

The machine below uses the two velocities from
[the steering construction](../steer/README.md). It has one
fixed transition and one terminal branch. Its computational power
remains open.

## A bit 113 places into memory

```sh
python3 -m research quick_library_steer_word 116152 19
python3 -m research quick_library_steer_word 0x2000000000000000000000001c5b8 60
```

These two rows differ only at physical site 162. Both complete
18 passes. At tick 209, site 64 holds the nineteenth decision.
The first row turns and reports by tick 481. Native replay locates
its first report at tick 418. The other keeps going east and stays
silent forever.

[QuickLibrarySteerRead.lean](../../../Rule30/QuickLibrarySteerRead.lean)
proves the one-cell difference, the common 18 passes, opposite
decisions at tick 209, a report by tick 481 and permanent silence.
The exact value 418 is a finite replay result. The second argument
to the Python command limits the test only.

## The transition

Use low bit first throughout. The left background is the 137-cell
steering plate aligned to the head at site 19. Put the 30 bits of
`0x2a9c7f2a` at the head. Then write the input literally from site
49 onward, with a zero tail. Let w be the integer in those cells.

Each pass takes 11 ticks. On entry with the head at j, the word is
stored starting at j + 30. The physical bit at j + 27 at the end of
the pass tests

```text
w mod 32 = 19    or    w mod 64 = 37    or    w mod 128 = 69.
```

At the same tick, the new word begins at j + 31. Define

```text
G(x) = x XOR ((x >> 1) OR (x >> 2))
advance(w) = G applied 11 times to ((w << 10) OR 0x2a9).
```

This is the whole word update, including all high cells. On a miss
the complete row is again ready, with head at j + 1 and word
`advance(w)`. On a match the new 30-cell head is `0x1e9c7f2a`.
That pattern starts the return regardless of every cell to its
right. Measured from the start of the matching pass, a standard
westbound marker occurs at one of two checkpoints.

| Tick | Marker site |
| ---: | ---: |
| 142 | j − 12 |
| 153 | j − 11 |

From there it travels 19 sites west every 65 ticks.

Each pass moves the highest one of a nonzero word ten places farther
from its new low bit. The transition is injective. An external
inverse can recover every earlier word given the number of passes.
In particular, there is unbounded growth during infinite runs.
Every input with `w mod 4 = 2` escapes east forever. So does zero.

## An exact stationary comparison

Compare sites −137 and 0 every tick. A difference is a report.
Until the matching pass, both sites stay on the same periodic
background and agree. If they continued to agree, the whole left
half through site 0 would stay on that background by induction.
In the induction step all sites below zero depend only on the
previous half. Site 0 then agrees with site −137 by assumption.
A returning marker must eventually be at or left of zero, where
its first bit differs from the background. Hence a report is
unavoidable.

This is a fixed two-site predicate. No phase, synchronization
pulse or test deadline enters the comparison.

## Verification and limits

* [SteerWord](../../../Rule30/QuickLibrarySteerWord.lean) proves the
  decision, full update and restored head on a miss.
  [SteerMotor](../../../Rule30/QuickLibrarySteerMotor.lean) proves the
  return on a match. It uses exhaustive prefix implications in
  the Lean kernel with arbitrary further extensions.
* [SteerMonitor](../../../Rule30/QuickLibrarySteerMonitor.lean) proves
  eventual reporting equivalent to reaching the logical test.
  [SteerGrowth](../../../Rule30/QuickLibrarySteerGrowth.lean) proves
  growth, recovery and escape.
* [SteerEncode](../../../Rule30/QuickLibrarySteerEncode.lean) proves
  literal finite input loading between fixed tails and the
  whole-row invariant for every live pass.
* [Independent tests](../../../tests/python/quick_library/test_quick_library_steer_word.py)
  check all 4,096 fresh extensions for the first head update
  and replay full words and the stationary comparison on
  ordinary Rule 30 orbits without interventions.

This construction links a growing register to an autonomous
change of direction. The physical reader checks the low seven
bits. How deeply a future decision can depend on the original
data is open beyond the examples. The external inverse does not
give the head a random-access operation. A programmable return
that resumes work on the same data and a universal simulation
invariant remain open.
