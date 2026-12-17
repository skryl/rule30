# A recurring receiver and the timing of a generated Siren flag

A fixed Rule 30 receiver can coexist with the complete
[Queue](../../compass_queue/overview/README.md) computation, including all commands
beyond the point where the two are joined. This works for the
[Siren](../../compass/siren/README.md) compiler and also for the earlier
[station](../../compass_queue/station/README.md) and its finite preparations.

**A physical connection that rejects unqualified signals remains open.**
There are two concrete obstacles. A low at the right address and time
also occurs on a board with no commands. And a bit sent directly from
that address to the receiver needs nearly the entire elapsed running
time again to get there.

## Keeping the full queue

The row has a fixed 155-cell period on the left and zeroes on the
right. The receiver occupies the left side. Choose any finite spacer
and retain the original Queue row from any chosen tap upwards. The
spacer can be empty. No further edits or resets occur.

Above the cut the moving rays remain identical to the original
board. Below it, recalibrate each tap by looking for the rightmost
change after a doubled strobe interval. Such a change always exists.
Far into the 155-cell wall, one can calculate a cell that disagrees
with its initial value. Its offset depends only on the tick count
modulo 310. This supplies a finite search bound at every depth.

The [splice theorems](../../../Rule30/CompassQueueSplice.lean) apply to this
new row. The installation already has strobe age E, the launch index
of its input. To calculate a reference at age zero for one tap, wait
until the age is a multiple of twice that tap's half-period. This is
a calculation from a finite part of the seed. No physical pre-run is
required. The reference is a whole row whose orbit at E is exactly
the mounted row. Thus the first-clearance interpretation of Queue
commands continues indefinitely, even below the cut. It still uses a
moving observer.

## The bit at the old end

Let d count the original input letters plus all four-bit packets
appended up to the **start** of the command. A copied packet and a
flag each count as one. Removed packets stay in this count. The tap
index for the test is k = 12d + 4. After the command, use the first
strictly later clearance of that tap's band. For output v the age of
this clearance is

```
E + t = 2^k × (floor(body(v) / 16) + 1).
```

The physical cell XOR its fixed reference bit is low exactly when
v is 0110. Since the body of this word is 2484, each issued low
satisfies

```
E + t = 156 × 2^k = 2496 × 4096^d.
```

For example, take the rules 1, empty, empty, empty, mark phase 1
and start with 1. The first command generates the one which later
marks. At compiled pop 4 the first flag uses tap 28 and age
41,875,931,136. These are **strobes**. One strobe takes P ordinary
ticks, where P depends on the program.

Every age of this form for d at least the input length also gives a
low on the corresponding calibrated cell, even on an initially empty
tape. At the previous clearance the cell was high. In fact the entire
half-row at and above the tap now matches the phase-zero reference.
Its entire subsequent history on those rays is a replay of that
reference. A clock that tests every such clearance would therefore
give false positives. The test needs the actual command history.

## The continuously armed receiver

The physical alarm watches 01 at fixed sites 0 and 1 on every tick.
While quiet, the left wall produces alternating low pulses separated
by six ticks and four ticks. At either pulse a guard on sites
−4, 0, 1, 3, 4, 5, 6 and 7 determines whether to admit the bit at
site 2. The guard never reads site 2. A qualified low produces the
first 01 exactly four or six ticks later. Conversely every first 01
has such a preceding low.

At the short pulse, if sites 1, 3, 4 are 0, 0, 1 and site 2 is high,
the next four ticks put 0010 on sites 1 through 4. The controller
then continues for six more quiet ticks, with 01 at **sites 1 and 2**
at the new short pulse. This statement holds for arbitrary data to
the right of site 4.

Let T = Pt be the elapsed tick count when a command issues a low.
In this placement its physical site S satisfies

```
2463 T ≤ 2495 (S + 160).
```

The age bound uses 16 E ≤ 2^k. The spatial bound comes from the
wall witness. A signal from S that changes site 2 after D ticks must
satisfy S ≤ D + 2, by the Rule 30 light cone. Hence

```
2463 T ≤ 2495 (D + 162).
```

This excludes a direct fixed-delay wire for unbounded T. It leaves
open a variable delay and earlier signals from the command.

## What is sufficient for an exact alarm

[Route](../../../Rule30/WatchHeadSirenRoute.lean) gives a conditional
reduction. Before any report every enabled aperture must either
have a certified standby value from a prior shield or carry a signal
from a genuine command. The first flag must have an enabled delivery.
For the transmission test, compare two diagnostic rows that differ
only at the sending site. Both possible bits must reach site 2 with
the correct polarity. The proof then uses the unedited row for
actual delivery. Under these hypotheses eventual fixed 01 is
equivalent to the marked cyclic tag computation. No general
construction satisfying these hypotheses is known here.

## Verification and negative controls

```sh
make orbit_fast
python3 -m research watch_head_siren --physical --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_siren.py
```

The physical examples use the compact two-cell header with P = 32
to test storage and the receiver. This header contains no program.
The command ages above are calculated separately.

* With a delayed test spacer the first 306 enabled apertures see
  high, including 301 verified ten-tick returns. A low at tick 3,066
  produces 01 at tick 3,070. This is a **false positive** from the
  spacer alone.
* At tick 79,840 on the empty compact tape the scheduled low occurs
  at site 79,840 for cut 1 and at site 79,847 for cut 4 with the
  supplied six-bit preparation. The reference bits are 1 and 0.
* On a separate, permanently silent preparation a one-cell diagnostic
  flip at tick 79,840, site 79,847, changes fixed site 10 at tick
  405,690. Sites 0 through 9 agree at that sample. This finite test
  shows sensitivity outside the protected region. The shield
  [stays silent](../../../Rule30/WatchRanks.lean) on the ordinary trajectory.

Import [WatchHeadSirenEcho](../../../Rule30/WatchHeadSirenEcho.lean) for all
theorems under `Rule30.Rotor.Front.Pair.Compass.Queue.Tower`.

| Result | Main proof |
| --- | --- |
| Moving-frame wall witness and station splice | [Wall](../../../Rule30/WatchHeadSirenWall.lean), [Port](../../../Rule30/WatchHeadSirenPort.lean) |
| Effective age-zero reference and unrestricted Queue run | [Origin](../../../Rule30/WatchHeadSirenOrigin.lean), [Path](../../../Rule30/WatchHeadSirenPath.lean) |
| Issued flag and its first appearance | [Output](../../../Rule30/WatchHeadSirenOutput.lean), [Issued](../../../Rule30/WatchHeadSirenIssued.lean) |
| Recurring aperture and first-hit characterization | [Aperture](../../../Rule30/WatchHeadSirenAperture.lean), [Window](../../../Rule30/WatchHeadSirenWindow.lean), [Listen](../../../Rule30/WatchHeadSirenListen.lean) |
| Fixed exterior encoding | [Install](../../../Rule30/WatchHeadSirenInstall.lean) |
| Geometric age and empty-tape replay | [Timing](../../../Rule30/WatchHeadSirenTiming.lean), [Scale](../../../Rule30/WatchHeadSirenScale.lean), [Echo](../../../Rule30/WatchHeadSirenEcho.lean) |
| Distance, transmission time and conditional alarm | [Lag](../../../Rule30/WatchHeadSirenLag.lean), [Wire](../../../Rule30/WatchHeadSirenWire.lean), [Route](../../../Rule30/WatchHeadSirenRoute.lean) |
