# One launch cell for an eight-phase queue and its stationary detector

[Chord.shared](../../../Rule30/CopperChordResult.lean) uses physical cell **2** twice on
a single ordinary Rule 30 orbit. It is the first moving command's actual
rank-one tap, and it also supplies the stationary register's decision. The
two input rows at a given width differ exactly at that cell. There is no
separate copy of the bit in the tape header, clock field or detector.

## What the command changes

Start the eight rules of [Latch](../../../Rule30/DoubleRelayBobbinTrackLatchFixed.lean)
with payload `010` at phase two. For any nonnegative h take D = 2^(h+2)
and form a block of 5D symbols with one high at zero-based offset 2D. Begin
with the control bit, five zero commands and the usual eight-cell encoding
of that block. The queue length is 6 + 40D.

The high command writes one complete zero record. Six commands in, both
runs reach a standard Latch input. The added record changes the length
residue and thus the subword selected at the next sweep. The high run loses
its sole high and eventually enters the singleton cycle. Three high heads
spaced ten commands apart then recur every 40 commands. The low run keeps
its high, reaches the five-symbol cycle and never has that triple.
[Both runs stay live forever](../../../Rule30/CopperChordCycle.lean).

## What the detector sees

One fixed 40-instruction script permutes the four returning register states.
At site −948 compare a 4,096-sample column with the fixed lamp word. Report
an isolated match, meaning a miss, a hit and a miss at intervals of 13,270
ticks. The test slides continuously. Its start times on a high run are
54,183 or 186,883 depending on a *single fixed calibration bit*, followed
by all increments of 530,800. On a low run there are no reports. The last
sample arrives 30,635 ticks after the reported window start.

[Calibration](../../../Rule30/CopperChordKey.lean) uses a finite period search on
the common western supply. Its result is independent of the input and of
the width. The search bound is enormous. Both values have been covered
without evaluating the search. The corresponding return at cell 1
excludes every power-of-two moving return far enough west. This supplies
[all moving ranks and all later parses](../../../Rule30/CopperChordClock.lean).
The west is eventually periodic with one common cutoff and period. The
east is eventually blank.

The detector recognizes **existence** of a triple for this family. It
reads the launch decision. It can report before the first triple and does
not hear later generated commands. A generated head controlling this
station at an unbounded, unscheduled date remains open.

## Verification

```sh
lake build Rule30.CopperChordResult
python3 -m unittest discover -s tests -p 'test_copper_chord.py'
python3 -m research copper_chord
```

The native check covers the first 19 stationary instructions at both
calibrations on a blank east. The source test executes ordinary cyclic
tag commands independently. The infinite coexistence with the translated
moving header and the absence of all false reports are Lean results.
