# A fixed alarm that also controls a bit flip

Four independent inputs arrive in a 26-site patch of the
[period-67 wave](PACKET.md). Let A = u AND v AND e. A physical
cell at site zero holds A at tick T. Twelve ticks later site five
holds **q XOR A**. The same orbit reports a failed conjunction
of all four inputs by five consecutive zeros at sites 0 through 4.

| Inputs | First five-zero event | Site 5 at T + 12 |
|---|---|---|
| A = 0, either value of q | T | q |
| A = 1, q = 0 | T + 10 | 1 |
| A = 1, q = 1 | Never | 0 |

The event uses a single fixed pattern and location. No time test
enters its definition. Rule 30 keeps running across a firing. Later
occurrences after a positive decision are allowed.

## Literal input

For k ≥ 0 take T = 65 + 137216k. In increasing site order starting
at −T−10, repeat this word in both directions.

```text
1010000111101010111101110100110101100111011000111010100101101010101
```

Replace just its first 26 bits at that location with the following
integer, starting at the least significant bit.

```text
0x48e87e XOR (0xac50 · u) XOR (0x8212a0 · v) XOR (0x2250100 · e) XOR (0xb · q)
```

The [masks are disjoint](../../../Rule30/SuccinctWestCubeFour.lean).
They use six copies of u, six of v, five of e and three of q, with
polarities determined by the wave. The remaining six cells are
constant. The phase at every absolute position is independent of k.
When all four inputs are high the entire row is the untouched wave.
[No phase ever contains five consecutive zeros](../../../Rule30/SuccinctWestDockQuiet.lean).

## The active handoff

The following observations all refer to one initial row. Any
western continuation beyond the patch gives the same results up
through the bit flip and on the subsequent eastbound ray.

| Tick | Site | Bit |
|---|---|---|
| T − 2 | −2 | v AND e |
| T − 1 | −1 | NOT A |
| T | 0 | A |
| T | 1, 2, 3, 4 | 0 at each |
| T | 5 | u |
| T | 9 | v AND e |
| T + 1 | 1 | A |
| T + 2 | 2 | A |
| T + 12 | 5 | q XOR A |

The [pair](../../../Rule30/SuccinctWestCubeWire.lean) is essential to
the value at zero. Two further [local dependence proofs](../../../Rule30/SuccinctWestCubeRun.lean)
test the target at site five. If the other 26 sites of its input
cone at T−1 are fixed, a free bit z at site −1 gives q XOR NOT z.
With the other 24 sites fixed at T, a free bit z at zero gives
q XOR z. These are separate truth tables of a cone. The [actual
execution](../../../Rule30/SuccinctWestCubeLatch.lean) has no interventions.

The [first arrival proof](../../../Rule30/SuccinctWestCubeFourRead.lean)
also works at every T = 65 + 17152k. It handles the initial
[three-control test](../../../Rule30/SuccinctWestCubeAlarm.lean) and
the delayed report from the target separately. The wider spacing
above guarantees the controlled flip as well. A
[list of patches](../../../Rule30/SuccinctWestCubeScan.lean), nearest
first and spaced by 137216, reports the first entry different from
1111. Later entries cannot affect its report or controlled flip.
A list consisting entirely of 1111, including the empty list,
remains silent forever. The proof gives no execution guarantee for
entries after the first failure.

## Two westbound pair observations

The [Grid clock](../../../Rule30/GridRevisitMajorityHigherScanBreak.lean)
tests one westward step of a pair. Its ordinary successor is 01
from 00, and 00 from any other pair.

With u, v and e all high, start observing at T − 65 and move one
site west per tick. The pair starts at sites −66 and −65. The
[four readings](../../../Rule30/SuccinctWestCubeBeat.lean) are
11, 00, 01, (NOT q)0. The first two transitions follow the ordinary
rhythm. A break on the third transition is equivalent to eventual
detection. On that branch, changing just the emitted high at site
−69 to zero in a [local cone test](../../../Rule30/SuccinctWestCubeBeatCause.lean)
prevents the report at T + 10 and reverses the target at T + 12.
This is a finite clock on the new packet. The original weighted
oscillator and its unbounded valuation problem remain separate.

A [single transition](../../../Rule30/SuccinctWestCubeBeatProduct.lean)
at the decision works for every assignment. Sites 1 and 2 read
11 at T − 1. Sites 0 and 1 then read A, 0 at T. A break occurs
exactly when the target flips relative to q. An ordinary transition
gives the alarm at T. There is no assertion of an earlier
uninterrupted rhythm at these sites.

## What continues

Let y be the actual result at site 5 at T + 12. A ray starting
there and moving one site east each tick carries all 256 values

```text
y XOR f(u, v, e)
```

for Boolean truth tables f, with index 4u + 2v + e. The same
[schedule](../../../Rule30/SuccinctWestCubeBankCode.lean) works for
all 16 assignments. Each offset d(f) is between 0 and 1502. At
delay 137216m + d(f), for **every** m ≥ 0, the
[physical bit on that ray](../../../Rule30/SuccinctWestCubeBankRead.lean)
has the specified value. For instance, after 82 ticks the original
q reappears. A [sensitivity theorem](../../../Rule30/SuccinctWestCubeBankUse.lean)
shows that changing the one input y to any local truth-table query
changes every such output.

The same four offsets 0, 12, 20 and 22 from the ray show a
[recurring register](../../../Rule30/SuccinctWestCubeBankPins.lean).
Write r = q XOR table 0x9f and s = q XOR table 0xc6 with the
same input index. Each of r and s takes both possible values
for each setting of the three controls.

| Delay within each cycle | Offset 0 | Offsets 12, 20, 22 |
|---|---|---|
| 306 | r | u, v, e |
| 322 | r XOR u | u, v, e |
| 440 | s | u, v, e |
| 490 | s XOR v | u, v, e |
| 734 | s XOR v XOR (u AND v) | u, v, e |

[Independence holds at every tick](../../../Rule30/SuccinctWestCubeBankTrack.lean).
Changing q toggles the bit on its ray and preserves every site
strictly east of that ray, including every other control. In particular
at delay 440 either target value can occur with the entire eastern
half fixed. Both initial rows can have arbitrary western continuations.

These register relations use the encoded family, with its other
sites correlated. They do not establish that arbitrary surrounding
cells or independently changed control pins implement the same map.
The wave repeats, so the accessible information in this construction
is bounded. Choosing f is an external choice of readout. The alarm
at sites 0 through 4 requires no such choice. This construction
establishes neither a new hardness bound nor universality.

## How the period is proved

One 536-tick return restores the eastern periodic supply. The
[transport lemma](../../../Rule30/SuccinctWestCubeTransport.lean)
allows arbitrary packet widths and phases. A [16-ray
certificate](../../../Rule30/SuccinctWestCubeCode.lean) and the
[terminal approach](../../../Rule30/SuccinctWestCubeRead.lean)
handle the early decision. For the controlled flip, the kernel
[checks 256 lanes](../../../Rule30/SuccinctWestCubeRoll.lean)
covering 16 assignments and 16 successive sections. Each section
lasts 8576 ticks. The [physical step](../../../Rule30/SuccinctWestCubeRollStep.lean)
and [induction](../../../Rule30/SuccinctWestCubeRollRun.lean)
restore the entire moving half starting seven sites west of
the control packet. This proves recurrence on the original orbit
without modifying the western half.

## Replay

```sh
make orbit_fast
python -m research.general.complexity.cube --backend avx512 --deep
python -m research.general.complexity.cube --backend avx2 --deep
python -m unittest discover -s tests/python/general -p test_complexity_cube.py
```

The [replay](cube.py) checks every input at k = 0 and k = 1, the
full initial scan through T + 10, the two independent local cone
tests, all 256 scheduled outputs and the four register offsets.
It checks a second cycle for k = 0 and a tape containing three
entries. The induction proofs cover unbounded delays and permanent
silence.
