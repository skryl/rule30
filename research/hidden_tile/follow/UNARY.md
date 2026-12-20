# All four operations on a one-bit register

The [register](REGISTER.md) can now execute **every Boolean function
of its current bit**. Each instruction has the same size and timing.
The current bit is one physical cell and the output of one operation
is the actual input to the next. The [Lean theorem](../../../Rule30/HiddenFollowUnaryOrbit.lean)
covers all instruction numbers on one ordinary Rule 30 orbit.

| Opcode | Operation | Input 0 gives | Input 1 gives |
| --- | --- | --- | --- |
| H | Hold | 0 | 1 |
| N | Invert | 1 | 0 |
| 0 | Clear | 0 | 0 |
| 1 | Set | 1 | 1 |

Inversion adds a state-dependent update to the
[earlier three operations](SCRIPT.md). Each slot now takes
3742 ticks and 4983 initial cells. The previous three-opcode
construction used 92,352 ticks and 124,176 cells per slot.

## A run without edits

With A = 1, B = 0, C = 1, site zero first reads A OR B at
tick 155 and then (A OR B) AND C at tick 375. The starting
register equals the complement of the latter bit. The program
`NHNN0H1N` runs as follows.

| Operation | Tick | Site | Register |
| --- | --- | --- | --- |
| Initial | 1909 | −503 | 0 |
| Invert | 5651 | −1744 | 1 |
| Hold | 9393 | −2985 | 1 |
| Invert | 13135 | −4226 | 0 |
| Invert | 16877 | −5467 | 1 |
| Clear | 20619 | −6708 | 0 |
| Hold | 24361 | −7949 | 0 |
| Set | 28103 | −9190 | 1 |
| Invert | 31845 | −10431 | 0 |

No program-dependent choice of time or position is needed. Reading
number n always uses tick 1909 + 3742 n and site −503 − 1241 n.
For a finite program, each later slot holds the final value.
An independent [causal test](../../../Rule30/HiddenFollowUnaryTrajectory.lean)
assigns just one of the readings to a trial bit. Every subsequent
reading then follows precisely the remaining program starting with
that trial bit.

## What this computes

Choose H for each zero of a binary input and N for each one.
The register now stores its initial value XOR the parity of the
input bits consumed so far. The length can be arbitrarily large.
A periodic tail of N instructions instead of H gives an oscillator
whose sampled cell flips on every return, forever. Its samples move
west. Checking a single stationary site for that behavior would be
a different experiment.

The device can execute any prescribed sequence of one-bit updates.
Its mutable register still holds only one bit. The fixed sequence of
slots does not currently let a computed value choose a new program
counter, revisit a previous slot or address growing mutable storage.
The register alone supplies no stationary halt detector.

## How to inspect a slot

The [loader](../../../Rule30/HiddenFollowUnaryInput.lean) places
the first slot immediately west of site −2931. The following slots
continue west, each independently encoded. At index n the initial
clock phase is 16 + 32 n modulo 34. The four cells starting at site
−3483 − 4983 n identify the opcode after a correction depending
only on n modulo 17. The [decoder proof](../../../Rule30/HiddenFollowUnaryPins.lean)
covers every slot. With a finite program the western background
has period 84,711, and the eastern background is zero. Both are
independent of the three inputs and the entire program.

Each opcode uses a [3789-cell plate](../../../Rule30/HiddenFollowUnary.lean)
and the 1194-cell command carrying the following register sample.
The plate has its own period-34 idle cycle. The [cold tape
proof](../../../Rule30/HiddenFollowUnaryCold.lean) keeps every later
slot valid as the pulse crosses the current one. The
[seven-bit boundary check](../../../Rule30/HiddenFollowSevenMatrix.lean)
tracks all allowed seven-cell endings after the known part of the
pulse. This allows arbitrary cells further east. The
[eight certificates](../../../Rule30/HiddenFollowUnaryCheck.lean)
cover every incoming register value and opcode. Phase corrections
make the total sample-to-sample time identical on all branches.

## Replay

```sh
make orbit_fast
python -m research.hidden_tile.follow.hidden_tile_follow_unary 1 0 1 NHNN0H1N --extra 2
python -m research.hidden_tile.follow.hidden_tile_follow_unary 1 0 1 '' --tail N --extra 12
python -m research.hidden_tile.follow.hidden_tile_follow_unary 1 0 1 NHNN0H1N --flip 1
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_unary.py'
```

The first two runs use no intervention. The third is the separate
diagnostic assignment, flipping one cell immediately after reading
it. The tests compare a packed reference with the accelerated
light-cone sampler, check the four-cell decoder at all phases,
and regenerate the [certificate data](hidden_tile_follow_unary_proof.py).

The [signed tally](TALLY.md) lets each instruction record a contribution
from the old register before updating it, with a physical counter at the end.
