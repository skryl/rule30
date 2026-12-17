# One Drum Mirror installation for infinitely many bursts

The [reusable three-bit wire](../mirror_stream/README.md) can operate
indefinitely on a single installation. For each fixed wait n there is
one starting row with an eventually periodic western tail and a blank
east from site 19 onward. It works for **every infinite sequence of
three-bit inputs supplied at the write ports**, including choices made
during execution.

At each group the three sites are on the lane that moves 18 cells west
every 39 ticks. If A blocks have elapsed, input i is written at tick
39(A+i)+8 at site −1−18(A+i). The unmodified cell at tick 39j and site
−1−18j, with j = A+10+8n+3i, is the same bit. The wire resets itself
before the next group at A+21+8n. It handles an unlimited number of
groups at this rate. Its simultaneous capacity is still three bits.

## What requires input

With no writes the fixed installation emits the triple 100 forever.
An arbitrary stream on that same installation requires the point
assignments. These are input ports. A physical upstream producer
would have to drive them without disrupting the nearby cells.

There is also a pure Rule 30 version for any prescribed infinite
sequence of triples and waits. It compiles the sequence into the initial
western tail. For an eventually periodic sequence the initial tail is
eventually periodic. For a general sequence this guarantee does not
apply. An infinite preencoded input is a different resource from the
fixed periodic background of the controlled version.

## Lean results

[DrumMirrorInfinite](../../../Rule30/DrumMirrorInfinite.lean) proves that
extending a finite installation leaves its earlier cells fixed. Each
initial cell in the infinite installation can therefore be constructed
using a finite prefix of the sequence. The theorem `autonomous` checks
the actual launch and arrival sites on one untouched orbit.

[DrumMirrorPeriodic](../../../Rule30/DrumMirrorPeriodic.lean) proves that a
repeated suffix in the commands gives a repeated suffix of the unread
western half-row at two different times. The left-permutive recurrence
then forces an ultimately periodic spatial tail. The theorem
`fixedBase` uses the same initial row for every controlled stream at
the chosen wait. No numerical bound on a small or practical background
period is claimed.

## Finite checks

```sh
python -m unittest discover -s tests -p test_drum_mirror_infinite.py
python -m research drum_mirror_stream 100 100 100 --controlled
python -m research drum_mirror_stream 001 111 010 --controlled
```

The two commands use exactly the same initial cells. The first takes
no flips. The second sets the prescribed bits. The finite simulations
check prefixes of the construction. The unbounded guarantee comes
from induction in Lean.
