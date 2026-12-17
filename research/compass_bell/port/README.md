# One continuous return test for every marked cyclic tag table

Bell Port changes the [Bell alphabet](../overview/README.md) and puts a
permanent copy of the program and initial tape into the growing
register. At **every ordinary tick** an external reader supplies one
digit address j. The test at that address is always the same.

* Rays −12 through 0 must show `0000000000001`.
* The first 6j carry taps must all be zero.

A ray with index i at tick t is the physical cell at site t+i. The
listed bits are sampled together. There is no command-opening signal,
enable input or elapsed-time argument to the test. It fires exactly
at the beginning of each instruction that consumes a one in the marked
slot. This includes instructions on generated data. It stays quiet
while deleting symbols, writing appendants, crossing other addresses
and after an empty tape.

**The address controller remains external.** It moves at most one
digit per tick. Each move adds or removes six rays, whose spacing can
grow. The controller decodes the current row at each opening and
retains an unbounded trip length. These results do not give a fixed
local Rule 30 halt pattern.

## A generated instruction

Take the two rules `1` and the empty appendant. Mark the second rule
and begin on `1`. The first command consumes the input and writes one
new bit. The second command consumes that bit.

| Elapsed tick | Address | Event | Report |
| ---: | ---: | --- | --- |
| 0 | 0 | First pop begins | Quiet |
| 224 | 2 | First pop ends, append begins | Quiet |
| 288 | 2 | First unqualified header return | Quiet |
| 235,744 | 1 | Generated one reaches marked slot | **Yes** |
| 258,272 | 2 | Empty tape | Quiet |

The [proof](../../../Rule30/CompassBellPort.lean) identifies tick 235,744 as
the sole report on the entire infinite run. In a separate finite check,
`orbit_fast` evolved the installed 8,032-cell patch between fixed
backgrounds. The [replay](compass_bell_port.py) inspected 54 raw cells
on all 258,273 rows through the empty launch, including both endpoints.
It also matched the decoded program and tape at every opening.
On the empty input the 13-cell header first returns after 352 ticks.
The full test remains silent forever.

## Why the internal pulses disappear

Measure age T from the preparation seed. The installation itself starts
at a positive age. In slot j use a time unit U = 32 × 64ʲ. The
13-cell header recurs exactly every 416 ticks. The next carry tap
doubles the return period, and all initial taps are zero. The test
at j therefore says exactly that **13U divides T**.

Write T = UQ at a launch. Give each nonempty status a number i.

| Current status | i | Q modulo 26 | Raw ray 11 |
| --- | ---: | ---: | ---: |
| Marked one | 0 | 13 | 1 |
| Unmarked zero | 1 | 15 | 0 |
| Unmarked one | 2 | 17 | 1 |
| Marked zero | 3 | 19 | 0 |
| Empty | | 2 | 0 |

Encode an empty tape by Q = 2. Prepending a symbol changes the
quotient of the suffix from R to Q = 64R − D. If the following status
is i′, pick D = 13 − 2i − 2i′. With no following bit pick D = 11 − 2i.
The resulting Q has the residue in the table. Waiting DU ordinary
ticks now reaches the suffix at the next address. During the pop,
T/U starts at a residue between 13 and 19 and increases to at most 26,
excluding the right endpoint. Its only possible multiple of thirteen
is 13 at the initial tick of a marked one.

A nonempty update has a [trip](../../../Rule30/CompassBellPortRide.lean) with
pop duration P, total duration F and new end address K. At elapsed
tick e inside it the address is

~~~text
min(K, j + max(0, e+2−P), j+1 + (F−e)).
~~~

One tick before clearance the reader moves to j+1. It continues
toward K and returns to j+1 at the next launch. The age throughout
this trip is at most twice the time unit at K. No contact is possible
there. Between the head and K, every six-bit cost occupies at least
one and at most thirteen units. That leaves enough separation from
both neighboring multiples of the larger time unit to cross those
addresses safely. The [gap inequalities](../../../Rule30/CompassBellPortSpace.lean)
prove this in both directions. An empty state advances from age 2U
to the next empty opening at 128U. Its address increments on the first
tick and the same silence bound applies.

## A permanent program under the clock

The [Bridge header](../bridge/README.md) is unchanged through
ray −12. Below it, a new bit either holds or flips after a period of
its two right neighbors. On a flip, start that ray at zero and
double the period. On a hold, store one bit of the permanent record
there. This rule always finds a storage site in at most three rays
by the [period growth bound](../../../Rule30/TransitStrideTriple.lean).

The record carries the original tape and a self-delimiting table,
including the designated slot and appendant width. A final high bit
anchors the left edge. In motion, comparing a cell before and after
the current period still reveals whether it flips. Aligning each
flipping cell to zero recovers the permanent bits in order. The
[phase-independent decoder](../../../Rule30/CompassBellPortFormat.lean)
therefore works on every row. Two distinct program and input pairs
cannot be [translations of each other](../../../Rule30/CompassBellPortInstall.lean)
at any pair of times. This avoids the particular shared-trajectory
argument in [Cook words](../../general/cook/README.md). It does not prove that their sets
of freely occurring words differ.

At each opening the reader also recovers the live tape from carry
taps. The original input serves to identify their positions. The
actual head cell on ray 11 chooses whether to use the selected
appendant. A [second implementation](../../../Rule30/CompassBellPortPair.lean)
compares a bounded part of the fixed record and observes two sites
that stay still throughout each read. Their locations and duration
depend on the address and the duration has no constant upper bound.

[Record placement](../../../Rule30/CompassBellPortLane.lean) ·
[Zero taps](../../../Rule30/CompassBellPortQuiet.lean) ·
[Launch recovery](../../../Rule30/CompassBellPortDecode.lean) ·
[All ticks](../../../Rule30/CompassBellPortClock.lean) ·
[Source equivalence](../../../Rule30/CompassBellPortSource.lean)

~~~sh
lake build Rule30.CompassBellPort
make orbit_fast
python3 -m research compass_bell_port
python3 -m unittest discover -s tests -p test_compass_bell_port.py
~~~

The replay uses the 416 different header words to recover the clock
phase directly. It integrates temporal columns to solve for the
record and carries from a snapshot. Its numerical limits on cone age
and column size are for the replay only.
