# Parallel eight-rule input lanes

One literal Rule 30 run takes **any finite binary input word** through
three complete passes of the payload-0101 program. On another coding,
duplicating each useful bit gives **four complete passes**. The length
of an individual pass can be arbitrarily large. The pass count in
each theorem is fixed.

## Three passes with no width supplied

Write the initial bit word as X letters, with phase 4. The eight
appendants are given by the [same compiler as the short clock](window.md).
For an input of n letters, place one lane per letter on a period-five
carrier, centered at 252 + 6000i for i from zero through n−1. A one
leaves the lane unchanged. A zero clears the site two places west of
its center and sets the site two places east. One more high at
252 + 6000n + 1201 marks the end. Everything else is constant.
The finite patch uses period `00111` to the west, indexed outwards,
and `11100` to the east. [Encoding](../../../Rule30/TrackSpoolEnd.lean)

| Tick | Readout from the current row |
| ---: | --- |
| 0 | The X letter of every input lane |
| 367 | One Y script of 12 or 36 bits per lane |
| 375 | X of the concatenation of the outputs of the odd-indexed lanes |
| 742 | Y scripts for those generated X letters |

The observer finds n by probing the sites 252 + 6000i + 1201 + t
until the first high. The end mark follows the rightmost difference,
and a lane's own program is too far west to affect its guard.
[The exact reader](../../../Rule30/TrackSpoolDecode.lean) returns
nothing with n probes and the complete tape and phase with n+1
or more probes. Inputs of different lengths or different data bits
give different initial rows. The observer uses only the current row
and the date. Its expanding scan is external work.

Each lane is the local version of 00 or 01 in the
[short clock](window.md). The first X and Y sections are scaffolding
at the first two observations. Read the remaining X letter or Y
script. At 375 each selected lane contributes either the singleton 0
or 0101. If n is even, phase 4 still applies and the whole subsequent
Y script is used. If n is odd the phase is 0. Keep the first and last
12 bits of each possible 48-bit Y group. This fixed selection reads
the short Y1 Z scripts of phase 0. Each reading uses a physical
phase tap selected by length parity. Empty input is allowed.
[All words](../../../Rule30/TrackSpoolAny.lean) and
[finite-cone separation](../../../Rule30/TrackSpoolLanes.lean)
compare the result with literal cyclic-tag steps. The total step count
is the sum of the earlier tape lengths.

## Four passes under duplication

For an arbitrary useful bit b use two adjacent lanes containing b,
and read both X letters of each. Each bit now represents the four
source letters 0b0b. At ticks 0, 367, 375 and 742 read the
concatenation of the complete lane observations. The following table
counts tape bits per useful bit, before combining the blocks.

| b | 0 | 367 | 375 | 742 | 750 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 32 | 48 | 16 | 24 | 8 |
| 1 | 32 | 96 | 64 | 192 | 128 |

The zero case yields two singleton X0 visits. Their paired output is
one X0 and the phase returns to 4. To implement this, at 750 the second
lane in every pair reads its first X0 mark and phase from +300 and
+305, relative to that lane's shifted X position. Both sites are high
regardless of b. The remaining seven possible marks in that lane
still depend on the data. The observer chooses these two taps by
lane parity. It has the input width. The [four-pass proof](../../../Rule30/TrackSpoolTwin.lean)
does not copy a calculated tape back into the CA.

## Fixed alarm on an unmarked subfamily

This experiment uses the [encoding without the end mark](../../../Rule30/TrackSpoolCode.lean).
Each useful bit b represents 0b, or 0b0b with duplication. For a
nonempty useful word with at most one zero, all ones grow forever
and a zero anywhere forces eventual source exhaustion. After the
exceptional zero changes alignment, a later sweep leaves only
zeros. [Source proof](../../../Rule30/TrackSpoolSingle.lean)

The [alarm](../../../Rule30/TrackSpoolAlarm.lean) is 000 on sites
−2 through 0. If the first useful zero has index a then its first hit
is at 750 + 18000a ticks, or 750 + 36000a under duplication. With
all ones it never fires. The signal is launched at initialization.
It reports a restricted halting language. The width of the all-one
input cannot be recovered from this unmarked row.

The unmarked detector has proved false positives. For useful word
`0010001` with simple coding the source reaches the growing word 01
in five turns. For `01010010111` with duplication it does so in ten.
In both runs the detector fires. See
[Window counterexamples](../../../Rule30/TrackSpoolCounter.lean).
Neither the marker nor the parallel lanes give an arbitrary runtime
halt detector. A fourth general pass also needs parity communication
across lanes, since a singleton can change the phase of later visits.

## Replay

```sh
lake build Rule30.TrackSpoolCounter
python3 -m research.track.spool.lanes 101100110
python3 -m research.track.spool.lanes 101100110 --duplicate
python3 -m unittest discover -s tests/python/track -p 'test_track_spool*.py'
```

The [packed replay](lanes.py) advances all sites of a shrinking
interval using ordinary Rule 30. The [tests](../../../tests/python/track/test_track_spool_lanes.py)
check every ordinary input up to length five and every duplicated
input up to length four, along with width and alarm examples.
