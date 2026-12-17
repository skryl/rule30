# A two-letter stationary alarm after repeated appends

Watch **000101101 at absolute sites −7 through 1 on every Rule 30 tick**.
Use the cyclic appendants 1, 1, empty, 0, 1. Phase 2, counting from
zero, is marked when its head is a one. Thus the marked instruction
itself has an empty appendant.

For each n ≥ 0 the construction covers four input tapes of length
4n+2. The first 5n commands are unmarked and have exactly n nonempty
appends. The resulting pair ab is selected by two distinct positions
of the initial tape. The next two commands consume both symbols and
append one for each one. Either appended one suffices for a mark
at step **5n+2**. The alarm realizes this OR on a single unedited
orbit for each input. It needs no counter or moving probes.

The two source positions can be arbitrarily far apart. At **every**
covered length, no Boolean function of any one source letter can
decide the result on the four tapes. This statement concerns source
letters. A packed Rule 30 cell can depend on several letters.

## Ordinary trajectories and single-cell tests

Put T = 10n. Add T to every tick in this table. Sites are absolute.
Here “first generated one” refers to the two commands after tick T.
The third column concerns the end of the two-command Queue, when the
mark is tested. On 00 that tape is empty.

| Pair | First generated one, tick and site | Marked launch | First 0110 at 25–28 | First alarm | Silent by this tick after one edit |
| --- | --- | --- | --- | --- | --- |
| 00 | None | Never | 2,099 | Never | No edit |
| 01 | 1,580 at 1,628 | 1,580 | 8,659 | 9,090 | 16,010 |
| 10 | 1,540 at 1,588 | 1,636 | 2,839 | 11,230 | 9,720 |
| 11 | 1,540 at 1,588 | 13,860 | 10,559 | 14,210 | 20,780 |

On the three positive branches, the first generated one is the
head at the first marked launch. Tap 7 is high at the write and
is the highest differing ray against a zero in its place. In the
last column a separate run changes **only this cell** at that write.
Each such change suppresses every future alarm. None occurs in an
ordinary run. On 00 the stationary receiver enters a closed silent
set by T+2,730 without any edit.

A report can depend on a write long before the marked launch. On
11 the launch precedes the alarm by only 350 ticks. This construction
does not send a signal all the way from the launch location during
that interval. The diagnostic concerns the earlier write.

## The input language

Set G(1) = 10000 and G(0) = 00010. Either group consumes five
commands starting at phase zero and emits its encoded bit. The
marked phase consumes zero. Start with W(0,ab) = ab. To obtain
W(n+1,ab), move the last letter of W(n,ab) to the front, replacing
it by its group. This gives precisely the four covered words at
each length.

After ten ordinary ticks the entire installation of W(n+1,ab)
becomes the installation of W(n,ab). Replacing **every** letter
of W(n,ab) by its group gives W(5n+2,ab). After 10 times the length
of W(n,ab) in ticks, this larger row has returned to the exact
encoding of W(n,ab). Its entire source tape has been regenerated.
No translation or reinitialization is involved.

For example, W(2,10) is 1000000010. The first ten commands consume
all ten original symbols and append 1 and 0. The next two consume
this pair and write a one. The launch at step twelve is marked.

## Encoding and scope

For a covered word w compute n by dividing its length by four and
rounding down. Each of the two source addresses starts at i = 0
or i = 1. For j = 0 through n−1, reset i to zero when i = 4j+1,
otherwise add five. The two letters at the resulting indices give
ab. Under a full substitution both addresses multiply by five.
Every letter of the input can depend on at most one of a and b,
which gives the single-letter exclusion.

The [Sentry](../sentry/README.md) installation of ab has core
0xABF1DE4 at 1–28, spacer 0x2499A at 29–47 and a 23-bit moving
register at 48–70. Pack the raw appendant bits 1101 between two
ones, yielding 55, low site first. Use
`walk(55 << 17, 1 + 4 × launch(0, ab))` for the register.
The [raw moving reader](../../../Rule30/CompassQueueFastRaw.lean) knows
the table shape 1, 1, 0, 1, 1. The six header cells repeat in
four ticks. The two durations are actual Queue commands.

The encoder computes T inverse Rule 30 steps from this installation,
solving each row from the blank right exterior. The period-155
left exterior synchronizes after 31 cells per two inverse steps.
The initial patch begins at 1−155n and occupies 70+145n cells.
Each prefix command takes two ordinary ticks. At a prefix command
boundary, locating the rightmost one at r gives the remaining count
(70−r)/2. Its 23-cell window ending at r recovers the two-bit data
and thus the current phase and tape. The observer can require an
unbounded search for this edge. It does not influence the detector.

**The prefix length is prepared from the input length.** The
prior commands use a compressed representation. The two final
commands use the moving Queue. The individual earlier writes have
no separate Queue tap certificates. No result here establishes
an alarm for arbitrary inputs or a first mark of unknown timing.

## Verification

```sh
lake build Rule30.WatchHeadTwinIndependence
make orbit_fast
python3 -m research watch_head_twin --groups 2 --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_twin.py -v
```

The replay checks finite cones and the four allowed input shapes.
Kernel results are under `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin`.

| Result | Lean modules |
| --- | --- |
| Physical Queue and diagnostic | [Twin](../../../Rule30/WatchHeadTwin.lean), [Pulse](../../../Rule30/WatchHeadTwinPulse.lean), [Write](../../../Rule30/WatchHeadTwinWrite.lean) |
| Nine-site detector and early exclusions | [Alarm](../../../Rule30/WatchHeadTwinAlarm.lean), [Before](../../../Rule30/WatchHeadTwinBefore.lean) |
| Source, preparation, passive reader and installation | [Source](../../../Rule30/WatchHeadTwinSource.lean), [Past](../../../Rule30/WatchHeadTwinPast.lean), [Install](../../../Rule30/WatchHeadTwinInstall.lean) |
| All-tick simulation, exact returns and input independence | [Verdict](../../../Rule30/WatchHeadTwinVerdict.lean), [Return](../../../Rule30/WatchHeadTwinReturn.lean), [Independence](../../../Rule30/WatchHeadTwinIndependence.lean) |
