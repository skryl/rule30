# A computed bit steers a marker in either direction

A physical AND gate chooses whether a Rule 30 marker travels left or
right on the same 137-cell periodic background. A separate encoding
turns an outward trip into a return trip after any requested number
of increments. One fixed 54-cell detector watches the station at
site zero throughout either experiment.

```sh
python3 -m research quick_library_steer --gate 10 --steps 20
python3 -m research quick_library_steer --gate 11 --steps 20
python3 -m research quick_library_steer --steps 17
python3 -m research quick_library_steer --steps 17 --escape
```

The gate runs return the first report at tick 1,369 and permanent
silence respectively. The third run travels right for 17 increments,
turns, and first reports at tick 27,877. The fourth keeps moving right.
Replay tests a finite horizon. Lean proves the travel laws and the
absence of any report on the escaping runs.

## Two velocities on one medium

Number sites relative to the marker. At negative sites i put bit
`i mod 137` of `0x616731d99ced277392fc8e7f03e9c0c217`, with bit zero
least significant. Use the following low bits starting at site zero,
again with the least significant bit first. Every bit above the stated
width is free.

| Direction | Word | Width | Ticks | Displacement |
| --- | --- | ---: | ---: | ---: |
| Right | `0xaa9c7f2a` | 32 | 11 | +1 |
| Left | `0x8` | 4 | 65 | −19 |

The left material and the corresponding register return in coordinates
relative to the new marker. This repeats indefinitely. The leftmost
departure from the periodic background is a zero at the marker. The
next bit is one for right and zero for left. Changing only that second
cell from one to zero gives the complete initial condition for the
opposite direction.

In coordinates that move one site right per tick, both modes can
cross the same 420 sites. The rightward marker takes 462 ticks and
gains 42 physical sites. The leftward marker takes 325 ticks and loses
95. Both differences are exactly 137.

## Letting the gate decide

For inputs a, b and any n ≥ 0 put the marker site at J = 19(n+1).
The input patch begins at J−13. Its low 49 bits are

```text
0x14415285862da XOR (a × 0x9b00) XOR (b × 0x44000)
```

The masks are disjoint. On the left start with the periodic background
aligned at J−100. Use any right continuation. At tick four site J+1
holds a AND b. This is the direction cell of an operating marker.
For 11 it moves right forever. All other inputs send it to the
station, with the first report exactly at tick 4 + 65(n+1).

The detector on sites −53 through 0 requires 53 background bits
followed by zero. Seven cells at its left end pin down the background
phase. The [detector proof](../../../Rule30/QuickLibrarySteerAlarm.lean)
also checks the intervening ticks. For instance, on the approach
from site 57 the correct phase can occur at tick 58. The first
three updates protect enough of the left material to exclude an
early report then.

## Turning a moving marker

For any k ≥ 0 put the outward marker at J = 474k+19 and leave the
high suffix blank. The turn command is a finite change in the
initial row. Its rightmost changed cell is at J+1−10k. Its other
changes lie between 13k+19 and that cell. The comparison with the
outward trip has the following exact properties.

* At tick 11m for every m < k, the whole register is visible at J+m.
  Everything from eight sites before that position through the entire
  right half-line agrees with the outward trip.
* At tick 11k, the two rows differ at **only one site**, J+k+1.
  The approaching command has changed the direction from one to zero.
* The return starts at 19(25k+1). The first report is at tick
  11k + 65(25k+1) = 1636k+65. Without the command the detector
  never fires.

The encoder uses the inverse local rule from right to left. A 010
in the prescribed next row fixes the input bit immediately to its
left. The background has such a block close enough to synchronize
all inverse choices within 42 sites per backward tick. This bounds
the initial patch and leaves both periodic tails fixed. The large
offset J keeps the detector clear during the outward trip.
Every forward update is ordinary Rule 30.

## What remains open

The launch gate and the delayed turn are separate constructions.
The turn command and its distance are encoded initially. The results
do not yet let an arbitrary computation decide when to turn, branch
on the zero report, or repeatedly read and rewrite an unbounded store.

## Verification

Import [QuickLibrarySteerTurn](../../../Rule30/QuickLibrarySteerTurn.lean).
The namespace is `Rule30.Quick.Seven.Library.Steer`.

* [Cone](../../../Rule30/QuickLibrarySteerCone.lean) checks every possible
  extension at each prefix checkpoint using parallel lanes in the
  Lean kernel. [Steer](../../../Rule30/QuickLibrarySteer.lean) proves
  `Present.next`, `Present.repeat` and `Present.packet`.
* [Alarm](../../../Rule30/QuickLibrarySteerAlarm.lean) proves `arrival`,
  `never` and a simulation of the two travel modes.
  [Gate](../../../Rule30/QuickLibrarySteerGate.lean) proves the fixed-tail
  gate encoding, direction and NAND detection.
* [Back](../../../Rule30/QuickLibrarySteerBack.lean) proves the finite inverse
  construction. [Turn](../../../Rule30/QuickLibrarySteerTurn.lean) proves the
  command arrival, protected register, exact first report and escape.

The [replay](quick_library_steer.py) independently enumerates the
unknown prefix extensions and checks the physical orbit with the
native runner when available.
