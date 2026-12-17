# An automatic call before every data bit

Watch **site 11 on every tick**. When the last three bits are 000,
read **site 16 on the next tick**. A low there means yes. Resume
listening immediately. No dates, addresses, lengths or program
description enter this test. An observer can start from any tick.

[Call.fixed](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCallPulse.lean)
proves the following for each two-counter job compiled to the fixed
five-rule [Pulse](../../../Rule30/PentaPulse.lean) system.

* Both branches produce infinitely many announcements. There is one
  announcement per visit and none in between.
* A nonhalting job answers no at **every** visit.
* A halting job eventually answers yes at every visit. A yes is
  already conclusive, however early the observer sees it.

The input has a finite literal eastern part and a dedicated **infinite
western preparation**. Computing the latter uses sample histories
and an unbounded calendar that can depend on the input. The detector
does not need this information. Constructing a finite or periodic
replacement for the western supply remains open.

## Why separate the two sites?

The original [Fence](../solo_fence/README.md)
watches only site 11 and emits 000 only on positive visits.
[Pulse.raw](../../../Rule30/DoubleRelayBobbinTrackSoloFencePulse.lean)
specializes that detector to the same class of two-counter jobs.
[Pulse.separated](../../../Rule30/DoubleRelayBobbinTrackSoloFenceSparse.lean)
shows that any two original reports starting at t < u satisfy
u ≥ 2^(3(t+103)) + 837t + 76,000. This excludes any eventual
period of the raw column on a halting job. The indicator of 000 is
eventually periodic exactly on the nonhalting jobs.

Call makes even the negative visits visible. Suppose a generated bit
leaves site 11+k at tick T. The [wire](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCallProbe.lean)
now ends five sites earlier at 16. It takes k−5 ticks. Put V = T+k−5
and D = V−5. Count initial control sites westward from 11, starting
at depth zero. The control plan ends as follows.

| Initial depth | Target observation | Value |
| --- | --- | --- |
| D−2 | Site 11 at D−2 | 1 |
| D−1 | Last open predecessor at site 16 on V−1 | 0 |
| D | Site 16 at V under a hypothetical high launch | 0 |
| D+1 | Site 11 at V−4 | 1 |
| D+2 through D+4 | Site 11 on V−3 through V−1 | 000 |
| D+5 | Next pilot begins at site 11 on V | 1 |

The pulse uses the four depths after D. They cannot reach the
data pin by its appointment. The [all-tick proof](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCallRead.lean)
also excludes false announcements in the unlisted intervals.
[Call.gaps](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCallRow.lean)
bounds the next V from below by 2^(3(V+100)) + 837V + 75,000.
The gaps have no fixed upper bound.

On the [completed row](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCallSource.lean)
each answer comes from an actual appendant bit written by an
earlier high command. Setting the one generated cell at time T
changes the answer at V without affecting the preceding announcement
or any earlier sample of site 16. The guarantee concerns that
decision. The changed orbit can diverge later.

The [western compiler](../../../Rule30/DoubleRelayBobbinTrackSoloFenceCallControl.lean)
starts with blank cells. Given T, k and the histories of two moving
rays strictly before T, it reproduces the entire fresh interval,
including the four announcement cells. The rays start at 11−(T−k)
and its eastern neighbor and move one cell east per tick. This limits
which data enter the compiler. The placement and the histories can
still disclose information about the computation.

## Finite replays

Run `python3 -m research double_relay_bobbin_track_solo_fence_call`. The small source with
appendants `1` and `01` uses the same whole-cycle advance as the
Fence replay. This is a separate finite example of the hardware.
The full five-rule calendar is treated symbolically in Lean.

| Input | Generated tape | Launch tick, site | Ready ends | Data tick | Answer | After launch flip |
| --- | --- | --- | ---: | ---: | --- | --- |
| 1 | 01 | 3584, 3575 | 7142 | 7143 | No | Yes |
| 11 | 101 | 27264, 27255 | 54502 | 54503 | Yes | No |

A four-visit bench circuit returns 0, 1, 1, 1 at ticks 55, 160,
294 and 564. Tests check every intervening tick, including restarts
inside each three-low announcement and a separate launch flip on every leg.
