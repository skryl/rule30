# Arbitrarily many zero commands before Runway

Prepend any number of **00** pairs to a one-letter or two-letter
input of [Runway](../flare_runway/README.md) or its
[second program](../flare_runway_live/README.md). The empty
tape is also included. Read **1010001110011100 at sites 2578
through 2593** every tick. No input, timing pulse or intervention
is supplied after initialization.

A single-valued simulation relates all these histories to the
corresponding cyclic tag computations. Its auxiliary moving
reader **changes calibration once** on the first one at site 78.
The detector does nothing special there.

| Tape | First one at 78 | Marked grandchild on program 1, ε | Only detector hit | Program 10, ε |
| --- | ---: | ---: | ---: | --- |
| 10 | 0 | 7090 | 27326 | permanently silent |
| 0010 | 54 | 7144 | 27380 | permanently silent |
| 000010 | 3510 | 10600 | 30836 | permanently silent |
| 00000010 | 224694 | 231784 | 252020 | permanently silent |

In each first-program example the marked head occurs at **site
7140**. A one-cell comparison changing that head at its own date
prevents all detector hits. The second program keeps writing
forever. The earlier zero commands affect neither verdict.

## Preparation and physical renewal

For m preceding pairs let

~~~text
T = 54 (1 + 64 + ... + 64^(m−1))
~~~

with T = 0 when m = 0. Let y be the ordinary 79-cell installation
for the selected program and final one or two input letters.
Construct the unique eastern-blank predecessor through T ticks,
solving right to left. Site i−1 of a predecessor is the
next-row bit at i XOR the OR of the predecessor at i and i+1.
Use the period-137 tail to the west and zero to the east. The
finite patch starts at

~~~text
B = −42T − ((−17T) mod 137)
~~~

and ends at 78−T. It has at most 215+41T cells. The [inverse
synchronization theorem](../../../Rule30/QuickLibrarySteerBack.lean) is
what allows the same periodic tails on every input. T depends
only on length. The inverse strip depends on the whole payload
and program.

The rightmost one at tick t is exactly at 78−T+t. All detector
sites are zero before T, when the orbit reaches y exactly. Site
78 is also zero throughout this prelude. At T, site 78 becomes
one. The same six cells as in the two-program construction now
recover the program and payload. Every Runway report date and
every veto date shifts by T. All sites retain their addresses.
This gives unbounded physical dates by scheduled preparation.
The number of data-dependent choices remains bounded.

## Two readings of the boundary row

One period-two raw Queue clock realizes every prefix command.
The zero at index i costs exactly 6·8^i physical ticks. After
2m such commands its moving header comes to site 77. At the
same tick, every dyadic tap aligns with its counterpart on y.
The original clock parses the remaining tape at address 6m.
The next clock parses that same tape at address zero. Both
use phase zero, the same header and the same appendant bits.
The second clock divides the first clock's accumulated age by
64^m. The substitution is in the auxiliary interpretation.
The physical dynamics remain ordinary Rule 30.

Continuing the first clock would give the same marked command
indices, with every subsequent duration multiplied by 64^m.
For example on **0010** its grandchild would occur at 453814,
well after the detector report at 27380. The simulation uses
the second calibration's actual launch at 7144. The veto is on
that launch. This distinction matters for any claim involving
one unchanged reader throughout.

Different lengths can share a later physical row. At any
labeled prefix tick, the positive remaining distance to site 78
determines both the initial number of zero pairs and the current
command index. After the boundary, the disjoint Runway histories
resolve all labels. Thus the simulation remains single-valued.

## Checks

Import `Rule30.CompassQueueFlareRunwayZeroResult`. In
`Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero`
see `works`, `single`, `renewal`, `commands`, `bridge`,
`tailReport`, `rate`, `dates`, `denial` and `descent`.

~~~sh
lake build Rule30.CompassQueueFlareRunwayZeroResult
make orbit_fast
python -m research compass_queue_flare_runway_zero 0010
python -m research compass_queue_flare_runway_zero 0010 --edit marked
python -m research compass_queue_flare_runway_zero 000010 --switched
python -m unittest discover -s tests -p 'test_compass_queue_flare_runway_zero.py'
~~~

The replay computes finite windows. Patch size grows exponentially
in input length. All-time claims and the arbitrary-length case
are Lean theorems.
