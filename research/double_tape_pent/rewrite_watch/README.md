# Reading every remote rewrite

A single detector reports every low incoming control bit, including at
time zero and after the last return. It watches one fixed window ending
at site −1. The [rewrite](../rewrite/README.md) operates on the
same row between consecutive readings. The reported control actually
travels to the next pending command and changes its high bit.

Choose a positive integer m before installing the program. Every pass
must return a phase in {0, 1, 2} for both possible command bits. Both
nonzero phases send a high control. Given distance k and payload length
D, require

```
T = 3209 + 11k + 73D
807 + T ≤ 1212m
```

There is no minimum distance. A ten-command device and m = 8 support
all distances from 0 through 450. The detector width is 1212m + 406
cells. Consecutive readings are separated by 1212m + 808 + T ticks.
The guard consists of key 1, then 3m copies of key 0, then key 1.
Its permutation is the identity on all three incoming phases.

## Infinite stream

Import `Rule30.DoubleTapePentRewriteWatchRun`. All names below are
relative to `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch`.

* `single` changes only site −2 between the two initial bits.
* `execute`, `Ready.launch`, `Ready.trace` and `command_bit` track
  the same row through each marker, remote write, packet and return.
* `report` characterizes detector hits at every tick. No interior of a
  marker, packet, or arithmetic payload can make an extra hit.
* `resume` applies after any intervention that restores the prescribed
  lower tape and a valid opening within 1212m ticks. It excludes early
  hits throughout that interval and covers the entire future stream.
  `changed` specializes it to a flip of the newly written command bit.
* `periodic` proves an ultimately periodic initial left half-line when
  the instruction stream is ultimately periodic. The right tail is
  blank from site 22.

The duration constraint is used for recognition. The tracking
theorems and periodicity require only the phase restriction.

## Finite program

Import `Rule30.DoubleTapePentRewriteWatchCode`. The finite form
`End.report` fires at the end of a prefix exactly when its result is
low. The empty prefix and full program count. After the final marker
the western stock absorbs the clock. No other time can give a hit.
`End.physical` and `End.output` supply the same period-101 left
exterior and blank right exterior for every such program.
`End.edited` and `End.resume` cover the future alarm set after edits.

For last opening time L, `End.Patch.finite` needs only sites from
−2 − L − 404(3m + 1) through 39. Both exteriors are then arbitrary,
and the guarantee ends at L. The two choices correspond to
`full=True` and the compact default in this replay.

```python
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass
from research.double_tape_pent.rewrite_watch.double_tape_pent_rewrite_watch import patch, wait

ops = Pass(0, 1), Pass(91, 1), Pass(12, 0)
watch = patch(ops, 0, full=True)
a, b, c, d = watch.ticks
assert watch.hits() == [a, c, d]
p = ops[1]
assert watch.hits(flip=(b+wait(watch.m)+p.date, p.site)) == [a]
```

The detector, delay bound and initial tape are independent of
intermediate arithmetic outcomes. For the infinite variant m must
bound every pass of the stream. Each pass still consumes a new slot
of the initial tape. An unbounded reusable register remains open.

```sh
lake build Rule30.DoubleTapePentRewriteWatchCode
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_pent_rewrite_watch.py -v
```
