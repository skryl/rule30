# A recurring five-site alarm on a 28-cell carrier

Five fixed sites distinguish an idle periodic row from a stream with
an active input pair. They report on the first arrival and again after
every restart. The test has no clock, counter or saved observations.

Two independent switches in a block produce a NAND at tick 11. The
computed cell determines which of two arrival times comes first.
Changing only that cell in the evolving row interchanges those times.
The ordinary run requires no intervention.

## Installation

Repeat the 28 low-first bits of `0x62d93f` on the whole line. This
rotates one of the carriers in [Rigidity](../../forward_loom/rigidity/README.md).
Number blocks from zero. At block n put p = 28(n+1). For switches a
and b, write 1−a and 1−b at p+4 and p+5. Both cells are normally high.
All other cells keep the carrier bit.

At tick 11, physical site p−4 reads NAND(a,b) **in every block
simultaneously**. Take the first block with at least one raised switch.

| Switches | Computed cell | First report | First report after flipping the computed cell |
| --- | --- | --- | --- |
| 11 | 0 | p−2 | p+5 |
| 01 or 10 | 1 | p+5 | p−2 |

These conclusions hold with arbitrary initial cells strictly beyond
p+14. If every block is idle, the detector stays silent forever.
Changing only the tick-11 cell in any one block of that idle row
causes a first report at p−2 and recurring reports thereafter.

For **every** restart r at or after the first report d, another report
occurs on the closed interval

```text
[r, 2r − d + 27].
```

This allows an arbitrarily long interruption. The upper bound grows
with elapsed time. The detector resumes checking every tick.

## Receiver

Read the five raw bits at absolute sites 0, 1, 3, 8 and 9. For bits
x(i) on the current row compute

```text
w = x(0) + 2 x(1) + 8 x(3) + 256 x(8) + 512 x(9).
```

Report exactly when w lies outside the set

```text
{2, 8, 259, 267, 521, 523, 768, 769, 770}.
```

The sensor stays at those sites, regardless of the number of idle
blocks. [Glint.select](../../../Rule30/DoubleRelayBobbinTrackPostGlint.lean)
proves that none of the unobserved cells is needed.

## Why the first arrival persists

Write C(i) for the repeated 28-bit carrier. Its ordinary evolution at
tick t is C(i−6t). On every diagonal with i+t divisible by seven,
the immediate western neighbor is low because all four positions
congruent to six modulo seven in C are zero. If the first differing
cell is on such a diagonal, Rule 30 carries that discrepancy west
forever at one site per tick. Its actual polarity can change. The
entire eastern side is unrestricted at launch.

A direct inversion at the first changed site 14+7n therefore
gives its first report at 5+7n. In the two-switch installation,
[Gate.live and Gate.release](../../../Rule30/DoubleRelayBobbinTrackPostGlintGate.lean)
use a finite light cone from p−24 through p+14. At tick 14 the
carrier has returned to its initial phase. For an active block, the
first discrepancy at that tick is at p−7 if the intermediate cell
was low, or p if it was high. This is true for either setting of the
one-cell diagnostic. The detector is undisturbed through tick 13.

For recurrence, track the possible ten-bit words on sites 0 through
9 during silence. Allow both exterior bits to vary independently at
each tick. Requiring at least one predecessor and successor in the
last set leaves the following numbers of words.

```text
288 → 119 → 71 → 46 → 29 → 21 → 18 → 17 → 16 → 15 → 14
```

The survivors form a single 14-cycle. A
[rank certificate](../../../Rule30/DoubleRelayBobbinTrackPostGlintRank.lean)
checks all 1,024 labels and 4,096 transitions in the Lean kernel.
A quiet interval agrees with one phase of the carrier except possibly
at its first and last ten ticks.

Two adjacent observations over k+1 ticks determine the initial cell
k sites to the west by left permutivity. This is the
[Echo](../../forward_loom/echo/README.md) recovery argument. If the whole proposed
restart interval were quiet, at tick r+10 the inferred phase would
match the row through the moving discrepancy and six cells farther
west. Those six unchanged cells force the carrier value at the
discrepancy for every possible temporal phase. This contradicts
the surviving difference. See
[exposed](../../../Rule30/DoubleRelayBobbinTrackPostGlintForce.lean) and
[again](../../../Rule30/DoubleRelayBobbinTrackPostGlintResult.lean).

## Scope

The inputs can be an arbitrary sequence of literal pairs. A finite
set of active blocks gives a finite patch with the same periodic
exterior on both sides. The first active pair determines the initial
date. Later reports certify persistence of the disruption. They do
not announce subsequent active pairs individually. This construction
does not supply a connection from an unrestricted evolving cyclic
tag queue to a quiet carrier. Proving that handoff remains open.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackPostGlintStream
python3 -m research double_relay_bobbin_track_post_glint --pairs 0011
python3 -m research double_relay_bobbin_track_post_glint --pairs 0011 --flip-block 1
python3 -m research double_relay_bobbin_track_post_glint 001 --suffix 101010
python3 -m research double_relay_bobbin_track_post_glint --certificate
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_glint.py
```

The first two examples fire at 54 and 61. The direct launch fires at
19. The tests cross-check packed evolution against literal finite
light cones, including the intermediate edit.

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Glint`.
In addition to the results above,
[Gate.diagnose and Gate.inject](../../../Rule30/DoubleRelayBobbinTrackPostGlintSwitch.lean)
handle the physical intervention.
[Gate.parallel, Gate.first and Gate.stream](../../../Rule30/DoubleRelayBobbinTrackPostGlintStream.lean)
cover simultaneous NANDs, the first active block and detection after
every restart.
