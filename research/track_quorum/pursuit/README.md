# A bounded path on the unshifted Queue

Read one bit per tick at position s(t) on the ordinary Rule 30 orbit.
A first occurrence of a word can announce a halt only if every looping
input avoids that word. The following restrictions apply with the
original origin and no added marker. Both
[Fixed](../../../Rule30/DoubleRelayBobbinTrackFixed.lean) and
[Twin.Fixed](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean)
are universal eight-phase compilers.

| Path | Words that give false positives | Timing |
| --- | --- | --- |
| Repeated visits to any one site, each eastward move at most one | 1 on every input | Arbitrarily late |
| Periodic choice between two neighbors, any location and period | 0, 1, 01, 10 on every input | Arbitrarily late |
| A period m containing at least floor(m/2) consecutive unit east moves | 0 on every sufficiently large input to a fixed CM2 loop | Choose any start date first |
| Period up to 32 from tick 64, sites at 64 and 65 in [−4,4] | Every two-bit word on every input | By 2198 |
| Period up to 16 from tick 64, sites at 64 through 66 in [−2,2] | Every three-bit word on every input | By 2199 |
| Period up to 10,000 from tick 64, only sites 0 and 1 | 11 on every input | By 11,385 |
| Any choice in [−4,4] from ticks 64 through 2199 | 00, 01, 10 on every input | By 1536 |

The last row even permits adaptive movement. Its exception is sharp
for this interval. A single periodic choice between 0 and 1 suppresses
11 for 50 trillion ticks on every input. Nothing here guarantees
continued suppression or subsequent recognition of a halt.
[Duet](../duet/README.md) achieves recognition with 11 using
a much more mobile, externally computed path.

## When a path keeps seeing zero

Suppose s(t+1) ≤ s(t)+1 and the sample is always zero after a cutoff.
Take the nearest one strictly east of the path, if there is one.
If adjacent, it remains high for the next tick. Otherwise the two
zeros immediately to its west create a new one one step closer.
In either case the high is still strictly east of the path, since the
path is assumed dark. Thus an eastern high can be tracked without
moving right.

[Descent](../../../Rule30/TrackQuorumPursuit.lean) uses the fact that
every fixed column eventually falls on a row with a westernmost one.
A tracked high cannot remain forever at a minimum position.
[Escape](../../../Rule30/TrackQuorumPursuitEscape.lean) makes the
consequence precise for any finite Queue input. Either the silent path
stays beyond the rightmost one forever after the cutoff, or its
position tends to minus infinity. All westward jumps are allowed.
[Returns](../../../Rule30/TrackQuorumPursuitPeriodic.lean) excludes both
alternatives for a path revisiting even one site arbitrarily late.

## When a path keeps seeing one

For neighboring sites i and i+1 let a(t) and b(t) be their states.
On an all-high run, if the probe selects the right site then b(t)=1.
If it selects the left one then b(t)=1−b(t+1). The subtle case is a
low b(t) with a high immediately east of it. This pair would persist,
since each subsequent low on the right forces a high on the left.
That contradicts a later high at i+1.

Thus any future visit to the right site fixes its earlier history,
and a(t) is the negation of b(t) AND b(t+1). Such visits must recur
since column i has arbitrarily late lows. Two seeds with all-high
readings on the same path would therefore have the same
[adjacent traces](../../../Rule30/TrackQuorumPursuitTwo.lean).
Left permutivity reconstructs their westernmost occupied positions.
[Uniqueness](../../../Rule30/TrackQuorumPursuitChange.lean) gives at most
one eventually all-high Queue word, even for a nonperiodic choice.
For a periodic choice, a row and its time shift by one period would
both qualify, yet their westernmost ones differ.

There is a separate argument for wide sweeps. A high at every tick of
n consecutive unit east moves forces the initial row to contain a one
followed by at least 2n zeros. [Fan](../../../Rule30/TrackQuorumPursuitFan.lean)
proves this by undoing the local rule on progressively shorter runs.
At the start of each run, the values on 2n+1 consecutive eastward
characteristics are therefore prescribed. Each period shifts the
interval of characteristic indices by m. If m ≤ 2n+1, these intervals
cover the entire sufficiently western tail. Two distinct inputs with
a sufficiently long common prefix must differ on one such ray, because
a rightmost disagreement travels east at speed one.

The [sweep theorem](../../../Rule30/TrackQuorumPursuitSweep.lean) applies the
[finite capacity bound](../../../Rule30/TrackQuorumRead.lean) to this tail.
After any chosen arming date only finitely many encoded words can stay
high. For a concrete looping family, at instruction zero increment Y,
then decrement Y and jump to zero. For every sufficiently large X and
every Y, both compilers yield a low after the chosen date. The threshold
may depend on the arming date. This argument alone does not prove
infinitely many lows on a particular seed.

## Periods and finite windows

[Words](../../../Rule30/TrackQuorumPursuitWords.lean) transfers the calculations
from the [common 36-cell reference](../../../Rule30/TrackQuorumHeader.lean)
to every input of each compiler. For each period m, consider trials
starting at 64 + m·d with 0 ≤ d < floor(2112/m). The positions in
the first two or three ticks of all such trials repeat. Nothing about
the other phases enters the test.

The [record](../../../Rule30/TrackQuorumPursuitRecord.lean) stores a column
as an integer whose bit k is the observation at tick k. Intersect
the trial mask with one shifted column per requested bit, complementing
a column for a requested zero. A set bit supplies all requested signs
in the same trial. The kernel checks
[10,368 pair choices](../../../Rule30/TrackQuorumPursuitPairs.lean) and
[16,000 triple choices](../../../Rule30/TrackQuorumPursuitGrid.lean).
[Trial](../../../Rule30/TrackQuorumPursuitTrial.lean) extracts real witnesses
from nonzero intersections.

A separate [period test](../../../Rule30/TrackQuorumPursuitThousand.lean)
eliminates periods through 10,000 for a probe choosing sites 0 or 1.
A row with 0100 at sites −1 through 2 has values 10 at the two
candidate sites, then 11 on the next tick. To avoid 11, the path
must choose site 1 now. A row starting 001 at the same positions
has the opposite requirement. The [two masks](../../../Rule30/TrackQuorumPursuitConflict.lean)
record all such dates from 64 through 11,384. For each shift from
2 through 10,000, one of the masks overlaps the other after shifting.
The [resulting witnesses](../../../Rule30/TrackQuorumPursuitMask.lean)
demand opposite choices at dates a period apart. A constant path
also has period two. No run of the source program enters this test.

[Uniform rows](../../../Rule30/TrackQuorumPursuitAdaptive.lean) give the
period-free result. Across all nine central sites the values at ticks
1243, 1244, 1245 and 1536 are respectively one, zero, zero and one.
There must be a rise somewhere after the lows and by the final high.

For [sharpness](../../../Rule30/TrackQuorumPursuitQuiet.lean), choose site zero
if its reference bit is low and site one otherwise. A sampled high
requires both sites high. Rule 30 then forces the eastern site low
on the next tick, so the selector must find a low. Repeating this
calendar with period 50,000,000,000,000 works on both universal
compilers for every pair completed strictly before the end of the
first period. Only the shared reference and time enter this schedule.
It is a mathematical construction, with no claim of economical storage
or computation.

For a replay using direct enumeration of trials, run

```sh
python -m research track_quorum_pursuit
python -m unittest discover -s tests -p 'test_track_quorum_pursuit.py'
```

The latest first completions in these enumerated trials are 1341
for pairs and 2136 for triples. These dates are numerical refinements
of the Lean bounds. The tests also check each final witness disappears
when its last allowed trial is removed.
