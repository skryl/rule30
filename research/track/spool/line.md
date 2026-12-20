# A mixed family through the first empty tape

Fix d ≥ 0 and one bit b. Supply 2^d copies of `0b` followed by
2^d copies of `01`, at phase 4 of the [eight-rule table](window.md).
The same ordinary Rule 30 trajectory now gives **every** complete
X and Y boundary, including the first empty pass and later passes.
A separate test on one generated X1 contact changes every future
configuration to the other branch. It also changes whether a fixed
three-cell detector reports at the deadline.

There are two useful ways to place the input. They have different
alarm guarantees.

| Installation | Input width | Fixed `000` on sites −2, −1, 0 |
| --- | --- | --- |
| Unmarked | Supplied to the observer | First hit at the first empty X. Silent forever for b = 1. |
| Marked | Recoverable on **every** raw tick | First hit at the first empty X. A live input gives a false hit 125 ticks after the deadline. |

Both use a 45-site patch between the same two period-five tails.
Its translation sets the width. The extra width mark is identical
on both branches. A reader with memory can distinguish the marked
cases by checking whether the first triple occurs on an even tick.
This parity test needs an external reader. [Late hit proof](../../../Rule30/TrackSpoolLineLate.lean)

## Why the mixed input collapses

Let X(k) be the tape after 2k passes and Y(k) the following script.
For b = 1 each X consists of 2^(d+k+1) pairs of `01`. They double
forever. For b = 0 the first cold singleton changes which positions
get selected on the next pass.

| k | X letters for b = 0 | Cursor |
| --- | --- | --- |
| 0 through d + 1 | 2^(d+1−k) zeros, then 2^(d+k) pairs of 01 | 4 |
| d + 2 through 3d + 3 | 2^(3d+3−k) zeros | 0 |
| 3d + 4 | One zero | 4 |
| 3d + 5 onward | Empty | 0 |

The leading singleton at k = d + 1 causes every pair of the growing
suffix to emit a single zero. At k = 3d + 3 the last phase-zero
singleton stays present for another turn and changes phase. The
next turn deletes it. One X letter occupies eight physical bits
in the tag tape. Each zero writes twelve Y bits in either phase.
A one writes 36 in phase 4. The Lean proofs compare every tape,
cursor and length with literal cyclic-tag evolution.
[Source](../../../Rule30/TrackSpoolLine.lean) ·
[Counts and stopping](../../../Rule30/TrackSpoolLineTape.lean)

## What the physical sites supply

The [rank construction](depth.md) supplies the control bit and its
complement at many separate sites. Each X and Y read takes the
same scheduled positions on both branches. Early observations
include a repeated suffix sampled from unperturbed material.
Beginning at k = d + 2 the entire variable part uses the dual rails.
The observer knows the layout change, both bank capacities, when a
constant cursor is appropriate, and the date. It removes all-zero
slots. These operations are significant. In particular the cold
capacity becomes zero on the scheduled stop turn.

For any fixed anchor, a single pair of rows, differing at one site,
supports all d by varying the observation schedule alone. A
translation aligns the stationary alarm. Write A(i) for the
[return-clock age](../../../Rule30/TrackSpoolCopies.lean), and
J for the X rank at the stop turn. Place the unmarked control at
10 A(J), giving a first hit after 30 A(J) ticks on the cold branch.
The physical signal travels from that cell independently of distant
slot contents. It does not perform a test of the tape length.

For any earlier X on either branch, changing only the final possible
X1 contact of the first bank redirects every later complete
observation. The intervention itself can leave an invalid X record.
On a live host a zero assignment also causes the first triple at
the intended deadline. The reverse edit suppresses it through the
deadline. The theorem makes no later silence claim for the repaired
host. [Readout](../../../Rule30/TrackSpoolLineRead.lean) ·
[Intervention](../../../Rule30/TrackSpoolLineChange.lean) ·
[Alarm comparison](../../../Rule30/TrackSpoolLineAlarm.lean)

For the marked variant start 30 ticks later with the active contact
ten sites farther west. Place a second defect 42 sites east of this
contact. Its rightmost discrepancy from the carrier persists on the
ray of speed +1. At tick t a local disagreement followed by 2t + 42
matching sites identifies the end uniquely. Testing candidate widths
in order therefore recovers d as soon as the search budget exceeds d.
The defect itself launches another triple. This explains the exact
failure of the unlimited detector on a marked live row.
[Construction](../../../Rule30/TrackSpoolLineEnd.lean) ·
[Marker](../../../Rule30/TrackSpoolLineMarker.lean) ·
[Encodings](../../../Rule30/TrackSpoolLineCode.lean)

## Replay and scope

```sh
lake build Rule30.TrackSpoolLineLate
python3 -m research.track.spool.line 1
python3 -m unittest discover -s tests/python/track -p 'test_track_spool*.py'
```

The [replay](line.py) compares symbolic ranks with a separate
eight-rule interpreter. The return times grow as a power tower.
The receiver and intervention tests use a shorter placement that
can be evolved tick by tick. With the marked control at 240 and
the width defect at 282, first hits occur at ticks 720 and 845.

This proves all-time scheduled readback on a restricted family
with an unbounded number of synchronized cold pairs. The only
independent data choice is b. A general queue would have to route
the changing parity across independent blocks and supply its own
layout and termination mechanism. Universality remains open.
