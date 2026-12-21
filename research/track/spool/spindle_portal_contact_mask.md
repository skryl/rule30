# One moving pulse crosses an arbitrary number of input sites

A [contact receiver](spindle_portal_contact.md) can place an independent
literal at every second site to its west. A live selector continues
to affect successive cells along a left-moving path exactly until the
first high input. All subsequent cells on that same fastest path agree
between the two selector runs. A slower effect is still possible.

```sh
python -m research.track.spool.spindle_portal_contact_mask 0001001
```

```text
avx512  first completed pattern at 1995
literal slots   0001001
side probe      00010011
selector 0      01010001
selector 1      10100001
different       11110000
```

The side probe reads the first high directly on **either ordinary
orbit**. Later side cells need not be the corresponding data bits.
The last line compares the two possible selector runs. It is a
causal test performed by the replay.

## Physical locations

The script `1?` reads selector a at site 1456. The other inputs are
literal changes to the common preparation, at sites −1996−2i for
i = 0, 1, … . The east is blank. All finite inputs share one fixed,
ultimately periodic western background. At tick 994 the two receiver
cells are ready. One tick later the cell at site 994 carries NOT a.
This pulse travels left over repeated storage positions.

The side probe is always at site 1988−t. A fixed word of 996 zeros
followed by one on this path is a local moving detector. If i is the
first high input, the first completed word occurs at tick 1992+i.
Padding the array with 996 leading zero slots suppresses all
startup false positives. If the input is all zero, the detector is
silent for all time. The AVX512 replay checks finite windows on
sufficiently large crops. The silence proof uses the full infinite
periodic tail. The detector travels at the edge of the light cone,
so [the finite-state bound](../../../Rule30/Edges.lean) applies.
This is **not a stationary halt alarm**.

At tick 1992+i the cell just east of the side probe differs across
the two selector runs exactly when all positions strictly before i
are zero. Each step transports the difference through the OR input
of Rule 30. A high at the side probe masks that input. Neither
another mask nor another copy of the original selector can restore
the difference along this fastest path.

For N data inputs, the one raw bit at tick **1992+N**, site
**−3−N**, therefore has full Boolean degree N+1. Taking its Boolean
difference in the selector yields exactly the all-zero test on N
data inputs, whose full mixed difference is one. Any pair of input
locations can implement an AND with suitable bit polarities and
fixed remaining inputs. This is a property of the truth table of
the raw cell. No Boolean difference or XOR of experiments is
performed by the physical evolution. Linear time and linear support
suffice. The repeating exterior, program and padding are fixed.
Boolean degree alone does not establish a complexity class beyond
finite-state computation.

## Lean checks

* [Reach](../../../Rule30/TrackSpoolSpindlePortalContactReach.lean)
  gives the step-by-step propagation criterion.
* [Array](../../../Rule30/TrackSpoolSpindlePortalContactArray.lean),
  [Sequence](../../../Rule30/TrackSpoolSpindlePortalContactSequence.lean),
  [Prefix](../../../Rule30/TrackSpoolSpindlePortalContactPrefix.lean) and
  [Mask](../../../Rule30/TrackSpoolSpindlePortalContactMask.lean)
  cover arbitrary finite arrays. The same mask test also works
  at late launches after earlier carry visits, with a larger
  preparation cost.
* [Line](../../../Rule30/TrackSpoolSpindlePortalContactLine.lean),
  [LineAlarm](../../../Rule30/TrackSpoolSpindlePortalContactLineAlarm.lean),
  [LineRoom](../../../Rule30/TrackSpoolSpindlePortalContactLineRoom.lean) and
  [LinePins](../../../Rule30/TrackSpoolSpindlePortalContactLinePins.lean)
  prove the fixed layout, first occurrence, all-time silence
  and periodic exterior.
* [LineDegree](../../../Rule30/TrackSpoolSpindlePortalContactLineDegree.lean)
  proves the exact selector difference, full degree and the
  two-input AND restriction.
