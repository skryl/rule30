# An early 0110 signal dies and a regenerated one gets through

The first two ones of a generated **0110** occupy real moving
Queue taps three sites apart. The first one travels west for a
tick. It meets the other one and the next site on its path is
zero. Removing just that other one restores the traveling one.

After any chosen positive number of complete flag doublings, a
later generated one travels west across **that same physical
site**. A fixed receiver first sees **01 at sites 0 and 1**.
Changing just this later head at its actual read prevents every
future report. A control input rewrites forever without a flag,
and never reports.

The [Lean result](../../../Rule30/QueueDialCollisionResult.lean) uses one
ordinary Rule 30 evolution per input. All edits below are separate
causality tests. This is a scheduled read of a specific live
queue family. The installation chooses which generation to read
and uses its command time. General detection of an unknown mark
remains open.

## The two productive inputs

Number the four cyclic tag phases from zero. A zero never appends.
The table on a one is

| Phase | Append |
| --- | --- |
| 0 | empty |
| 1 | 0110 |
| 2 | 0110 |
| 3 | 0001 |

The input `0100` has no adjacent ones. Its second pop writes
`0110`. Each of the two ones of every complete flag writes
a fresh flag. The input `0001` periodically rewrites itself.
Neither source drains. The event here is the presence of the
reserved word, as in the [Siren](../../compass/siren/README.md) halt routine.

| Command | Marked input | Unmarked input |
| --- | --- | --- |
| 0 | 0100 | 0001 |
| 2 | 000110 | 01 |
| 4 | 0110 | 0001 |
| 5 | 110 | 001 |
| 8 | 01100110 | 0001 |
| 10 | 10 0110 0110 | 01 |
| 16 | 0110 repeated four times | 0001 |

At command 4·2ᵈ the marked tape contains 2ᵈ complete flags. For
d ≥ 1 the later launch is at command J = 4·2ᵈ+2. This reads the
second high of the first regenerated flag. Its companion has just
appended another flag. The unmarked arm reads a low.

## The loss at command 5

On the marked run let R be the absolute site of the first head
at this command. The two high bits on Binary ranks 6 and 7 are
at R and R−3. The checked moving header and the real rank gap
give the following undisturbed triangle.

```text
             R−4 R−3 R−2 R−1  R
  read        0   1   0   0   1
  +1              1   1   1
  +2                  0
```

The eastern high reaches R−1. The two contributions from the
western high are already present when the next rule sees 111.
The output on the continuation at R−2 is zero. Setting R−3 to
zero at the read produces 001 on the middle line and a one at
R−2 instead. This is a physical loss on the indicated westward
path. It does not assert that every trace of the earlier pair
is erased elsewhere in the automaton.

## Later flight

The first [bank](../../../Rule30/QueueDialCollisionLayout.lean) uses raw
ranks for the earlier pair followed by low padding. The new
moving head rank J+1 is calibrated on the hypothetical
singleton zero at J. If P = 512 is the moving header period,
its cell toggles every P·2^(J+1) ordinary ticks and all higher
cells return. Replacing the hypothetical tape by b followed by
v adds

```text
P · 2^(J+1) · (b + 2 body(v))
```

ticks, where body sums (1 + digit)·2ⁱ from the head. Thus the
evolved physical cell contains b at the actual read. The
[clock proof](../../../Rule30/QueueDialCollisionClock.lean) recovers
the whole earlier retained interval from that same installation.
Every queue command has a valid parse and a unique move cost.
Toggling the late cell excludes all parses with the old head.

Write T for the absolute launch tick, F = T+1, and
L = T+F+1+u for any u ≥ 0. The launch site is 41L+31+F. A
blank interval carries b west at speed one for the next F−1
ticks. The wire crosses R−2 strictly after the early loss. A
one approaching from the west inverts the traveling bit on
the last tick. The [active-low panel](../../../Rule30/CouplerBit.lean)
at 41L then sees !b and sends exactly when the late head is high.

The stationary report is at T+F+72+129L. Site zero breaks its
13-tick rhythm one tick later. In the unmarked case the panel
locks and site zero never breaks rhythm. Both statements account
for every ordinary tick starting from the initial row.

## What was prepared

The installer takes the input and d. It uses the known tape
shapes to calculate each of the two read times as P times the
difference of Binary ages. It fits the blank flight and receiver
by inversion and recovers a finite patch with a 533-periodic
west and blank east. The two installations can differ extensively.
No phase or date is supplied to the detector. The choice of a
later read is still built into the patch. There is no autonomous
selection among arbitrary future copies here.

## Verification

* [Source and doubling](../../../Rule30/QueueDialCollisionSource.lean), [calibration](../../../Rule30/QueueDialCollisionWave.lean), [layout](../../../Rule30/QueueDialCollisionLayout.lean), [clock](../../../Rule30/QueueDialCollisionClock.lean)
* [Exact gap](../../../Rule30/QueueDialCollisionGap.lean), [old taps](../../../Rule30/QueueDialCollisionOld.lean), [collision](../../../Rule30/QueueDialCollisionLoss.lean), [same-site crossing](../../../Rule30/QueueDialCollisionPass.lean)
* [High-input wire](../../../Rule30/QueueDialCollisionWire.lean), [receiver](../../../Rule30/QueueDialCollisionReport.lean), [verdict and interventions](../../../Rule30/QueueDialCollisionResult.lean)

```sh
lake build Rule30.QueueDialCollisionResult
python3 -m unittest discover -s tests -p test_queue_dial_collision.py
python3 -m research queue_dial_collision
```

For the first doubling the replay finds successive rank gaps
3, 2, 1, 3, 3. On the marked arm command 5 is at tick 389632
and command 10 at 1504162304. The latter signal crosses the old
site 1503772662 ticks after launch. The replay independently
checks the local collision, dyadic ranks and a closed 360-bit
flight using cycle detection. It shortens the final receiver to
two links. Full installation, return length, and absence of
false reports at all times are Lean results.
