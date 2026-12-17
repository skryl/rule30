# Three independent digits change the spacing of physical contacts

Watch site 3, one tick at a time, for `000000001`. The first four
occurrences encode three independently writable digits. A one selects
a 22-tick gap and a zero selects a 33-tick gap. Each digit physically
reappears at site 5 exactly twenty ticks after the preceding start.
Changing only that cell to u changes whether the next candidate window
two ticks later is recognized. It is recognized exactly when u is one.

All of this runs on the same [Heddle](../heddle/README.md)
west. The register at site 2 already holds the high state. Timing comes
from the open side of the register. The tests never change the stock
or edit the ordinary orbit.

## Installation and output

Place the low-end-first word `0x3d598c9abb0130edc9575e4931e` at
sites 0 through 105. Set sites 11, 17 and 25 to the three input digits.
The western tail and sites −3 through −1 are as in Heddle.
Every site from 106 onward is free.

| Input | First four starts at site 3 | Write ticks at site 5 |
| --- | --- | --- |
| 000 | 3, 36, 69, 102 | 23, 56, 89 |
| 001 | 3, 36, 69, 91 | 23, 56, 89 |
| 010 | 3, 36, 58, 91 | 23, 56, 78 |
| 011 | 3, 36, 58, 80 | 23, 56, 78 |
| 100 | 3, 25, 58, 91 | 23, 45, 78 |
| 101 | 3, 25, 58, 80 | 23, 45, 78 |
| 110 | 3, 25, 47, 80 | 23, 45, 67 |
| 111 | 3, 25, 47, 69 | 23, 45, 67 |

If D is the start preceding a digit, then its value b is written at
site 5 at D+20 and copied to site 4 at D+21. Site 3 at D+22 reads its
complement. For b = 1 the next eight samples complete the word. For
b = 0 the word begins eleven ticks later instead. Only the decision at
D+22 is guaranteed under a replacement at D+20. Later ordinary reads
are proved for the unmodified orbit.

## Contacts keep coming

On every entrance with sites 2, 3 and 4 high, a contact starting at
11n+3 is equivalent to both sites 5 and 6 being low at tick 11n.
There are no other starts. No two consecutive turns are both contacts.
Every span of five turns beginning at turn 2 or later contains a
contact. Thus after the first eleven ticks each new start is between
22 and 55 ticks after the previous one. These bounds hold regardless
of what happens at the open eastern edge. They give recurrent physical
events with unbounded total duration, without prescribing further
payloads beyond the three input digits.

The 55-tick upper bound is sharp even on this installation. Use input
000 and the extension given by the 579-bit zero-padded low-first word
`0xa79b1d3d598c9abb0130edc9575e4931e` on sites 0 through 578.
There are contacts at 520 and 575 and none strictly between them.

## Verification

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace`.

* [port, channel, report and use](../../../Rule30/DoubleRelayBobbinTrackHeddlePace.lean)
  establish the gate, full-time observer and arbitrary live replacement.
* [read, common, schedule and trace](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceData.lean)
  verify the three independent sites and every start through the fourth.
* [write, steer, nextDate and admitAt](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceWrite.lean)
  connect each transported digit to the next admission.
* [noNext](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceGap.lean) and
  [bound and again](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceBound.lean)
  check all possible continuations via masks on sites 3 through 17.
  [sharp](../../../Rule30/DoubleRelayBobbinTrackHeddlePaceSharp.lean) checks the
  55-tick example.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddlePaceSharp
python3 -m research double_relay_bobbin_track_heddle_pace --check --all
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle_pace.py -v
```
