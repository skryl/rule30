# Beacon

An unbounded stream of raw Queue jobs can drive the
[period-13 Sound clock](../../compass_bell_seven_sound/port/README.md). At each
104-tick epoch a new job runs, regardless of every previous job.
The first occupied one either starts a packet or blocks further
packets permanently. There is no selected event time or last trial
in the receiver.

On a family of tapes for the cyclic program **1, 01, 0**, the
following four events are equivalent.

* The cyclic tag system reaches empty tape.
* The word **0010** appears at sites −3 through 0.
* Site 0 loses its period of 13 ticks.
* Three consecutive lows occur at site 0.

All site and time indices start at zero. Watch for 0010 on every
ordinary Rule 30 tick. The first appearance replaces the normal
0011 on exactly the first broken tick.

## A source with two outcomes

Split the input tape into triples. The installer uses the same
three choices at each position. It never examines the order of the
other triples.

| Triple | Appended on the first source sweep | Local Queue successor | Effect if first occupied |
| --- | --- | --- | --- |
| 000 | nothing | empty | transparent |
| 100 | 1 | 1 | packet |
| 001 | 0 | empty | permanent lock |

For the halting theorem the first generated tape must have one of
the following forms for some k ≥ 0.

    10 (100)^(3k)
    01 (100)^(3k)

For example, take either order of 100 and 001, followed by 3k
copies of 100 001 001. Insert any number of 000 triples anywhere.
At a fixed length, the first occupied triple can be arbitrarily far
from the start or the end as the length increases. Both orders have
identical populations. Both admit arbitrarily many later 100s.

Why does the order matter? After all L triples, the phase is zero.
The next two commands append 1 or 01 respectively. Each remaining
100 starts in phase two and appends one zero. This leaves either
1 or 01 followed by 3k zeros, starting in phase two. In the former
case the leading 1 appends zero and the tape drains. In the latter,
01 appends one and the run enters the cycle

    (1, 1) → (2, 01) → (0, 1) → (1, 1).

The first component is the phase. After **3L + 4 + 12k** commands
the first case has just halted and the other is at (1, 1). The
negative run writes forever.

## What the row actually does

For triple n use T = 104n. Let

    a(n) = 1 + 3n + 9n(n−1)/2
    d(n) = a(n) + 2 + 8n
    b(n) = 533 d(n).

At tick T read sites b+44, b+38, b+20 in that order. They contain
the literal triple. At T+1, sites b+49 through b+52 hold the raw
table 1010. A single fixed Fast.Clock with period 2 interprets
the first digit as a singleton tape at the start of the local job.
Its full parse determines a unique raw transition, using that
physical table. Zero reaches a complete empty parse in six ticks.
One reaches a generated one at the next phase in 98 ticks.
The occupied jobs still have the full raw table on the second
launch. The unmodified periodic background itself supports the
000 job, including the complete empty successor.

On occupied jobs the second head ray is high at b+135 on tick
T+98 for 100, and low at b+43 on tick T+6 for 001. Listing the
end bits in order and skipping 000 recovers the entire first
generated tape. This listing is an external observation.
In particular the low bit in the empty local parse corresponds
to a zero that the full source writes in phase two. The local
jobs do not implement a single moving Queue carrying the entire
tape through successive sweeps.

The physical alarm works without that listing. The first 100
after transparent jobs starts a Canal packet at b+82 on T+247.
Its 41-cell transfers take 129 ticks each, giving the first
stationary break on

    506 + 104n + 1677 d(n).

The Sound receiver has already returned on 37 + 8n + 129d(n)
trials. A first occupied 001 instead establishes a permanent
lock. This includes inputs on which many genuine later local
marks do occur. On an infinite sequence of 000 jobs alone the
background clock keeps its original phase forever. These stream
results allow any higher jobs, independently of the tape promise.
The promise matters for equivalence with empty tape. For example
a lone 001 leads to silence although the source eventually empties.

## One-site tests

Each comparison changes a single site on a separate copy, then
resumes ordinary Rule 30. The times below are relative to T and
the sites relative to b for the first occupied job.

| Input | Tick | Site | Cell | Stationary effect |
| --- | --- | --- | --- | --- |
| 100 | 0 | 44 | writer | silence forever |
| 100 | 1 | 49 | first raw appendant bit | silence forever |
| 100 | 98 | 135 | generated head | silence forever |
| 001 | 0 | 44 | writer | first break at T + 116 + 1677d |
| 001 | 6 | 43 or 42 | empty parse | first break at T + 116 + 1677d |
| 001 | 0 | 20 | third input digit | first break at T + 90 + 1677d |

Flipping either the positive writer or its rule bit also switches
the actual later head from high to low. The generated head edit
excludes every possible simultaneous true-head parse at that job.
Each of the two empty-parse edits removes the complete empty parse
at address 3.

## Assembly and scope

Keep the period-533 medium through 533a(0). The interval from
533a(n)+1 through 533a(n+1) depends only on n and that triple.
A 000 interval continues the medium. For 100 and 001 the two
fixed local profiles have 583 cells above the medium. Apply
the Rule 30 inverse with blank eastern boundary for 104n ticks
and take the indicated interval. A synchronizing 010 bounds the
western extent. The profiles and inverse recipe are fixed for all
tapes. A finite row appends one 001 terminator and blank space.
An initial segment of triples gives the same initial segment
of cells on every continuation.

This uses prepared **regular slots** and quadratic space. No
installer step finds the first occupied slot or evaluates the
halting predicate. The separate jobs and tape restriction leave
the unscheduled first mark of a general Queue open. This gives
no universality claim.

## Reproduction

```sh
python -m research forward_loom_beacon 000100001
python -m research forward_loom_beacon 001100
python -m research forward_loom_beacon 100001 --edit 98 1734
python -m unittest discover -s tests -p 'test_forward_loom_beacon.py'
lake build Rule30.ForwardLoomBeaconResult
```

The first example first breaks at tick 24088. The script samples
local cones, runs the source separately, and watches the four fixed
sites through the requested horizon or first break. Lean proves all
infinite-time conclusions.

In `Rule30.ForwardLoom.Beacon`, see `intrinsic`, `playback`,
`generated`, `stream`, `scheduled`, `prefixAgreement`, `separate`,
`Window.duration`, `Window.moves`, `Source.firstHalt`,
`Source.productive`, `Preset.report`, `Preset.never`,
`Preset.veto` and `Preset.raise`.
