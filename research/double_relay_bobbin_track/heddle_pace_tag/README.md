# Three independent packet lengths at a single receiving site

Start the two-rule cyclic tag table `(10, 010)` on three pairs
`a !a b !b c !c`. The only variable initial cells are at sites
**11, 17 and 25** in the [Pace layout](../heddle_pace/README.md).
Run Rule 30 without further assignments. All sites from 106 east
are arbitrary. The same reader handles all eight inputs.

**Look at sites −1 and 2 every tick. When both are low, take site 5.**
Discard the initial two readings `10`. Stop at the first zero after
the third subsequent one. The result is the **entire first generated
queue**, in order. Every bit is a raw head, including padding. The
reader has no length argument, predicted arrival date or table lookup.

| Input | Generated word | First tick of each packet | Last tick |
|---|---|---|---:|
| 000 | 010010010 | 23, 56, 89 | 111 |
| 001 | 01001010 | 23, 56, 89 | 100 |
| 010 | 01010010 | 23, 56, 78 | 100 |
| 011 | 0101010 | 23, 56, 78 | 89 |
| 100 | 10010010 | 23, 45, 78 | 100 |
| 101 | 1001010 | 23, 45, 78 | 89 |
| 110 | 1010010 | 23, 45, 67 | 89 |
| 111 | 101010 | 23, 45, 67 | 78 |

## From writer to head

The six original heads occur in order at (tick, site)
`(0,11) (1,12) (3,19) (4,20) (6,28) (7,28)`.
Each pair contains exactly one high. A leading high writes `10`,
otherwise the trailing high writes `010`. For a writer at command s
the first symbol has FIFO rank s plus the queue length just before s.
If that rank is 6+k, the bit reaches site 5 on tick 23+11k.

Changing a single initial digit from 1 to 0 leaves that packet's
starting time fixed and shifts **every later packet** by eleven ticks.
Every received head also controls a local event. Replacing just site 5
with u at its read tick makes site 4 equal u one tick later and site 3
equal its complement two ticks later. The nine-sample word `000000001`
starts on site 3 at that second tick iff u is high. The readout and
the stopping rule refer to the unedited orbit.

## Checks and scope

* [Source](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceTagSource.lean)
  gives the real queue, writers, ranks and packet boundaries.
* [Read](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceTagRead.lean)
  and [Pins](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceTagPins.lean)
  give the exact command cells, order and one-site causal test.
* [Stop](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceTagStop.lean)
  verifies the stream from tick zero and the first stopping prefix.
* [Shift](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceTagShift.lean)
  compares initial rows differing at a single digit.

Run `python -m research double_relay_bobbin_track_heddle_pace_tag 010`.
[Tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_heddle_pace_tag.py)
track every symbol's parent with an independent queue and check both
overrides of every generated symbol.

This realizes two passes of heads. It leaves open continued agreement
on the next generated queue and scaling to arbitrary numbers of pairs.
The stopping prefix marks the end of this pass. The program keeps running.
