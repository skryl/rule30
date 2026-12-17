# A finite signal line for the stationary pair

The [equal-length receiver](../sync/README.md) can move its positive
test into local signals. During live observation its input port
stores **no raw sample block**. A finite-state line converts the
adjacent Rule 30 bits into echo times. Two small color latches give
the answer. The scheduling control uses a countdown and two counters
bounded by elapsed time.

This line is an auxiliary machine. It occupies growing space separate
from the observed Rule 30 installation. It never edits or resets
that installation. The initial survey, control arithmetic for the
next wait, and the auxiliary line still prevent interpreting this as
a finite local marker in the original Rule 30 orbit.

Import `Rule30.TrackLyricWestProbeEchoCM`. The names below are relative
to `Rule30.TrackLyric.West.Probe.Sync.Relay`. The main results
`fixed` and `twin` cover both complete eight-phase compilers on every
CM2 program and initial state.

## Three returning signals

Number the raw pairs in one capture from 1 through D. At the origin
feed them into lane zero, tagging the last packet. Each subsequent
lane uses two consecutive packets from its western neighbor. The
earlier packet supplies its pair (b,c) and the current packet supplies
(a,d) and the tag. Send

    (a XOR (b OR c), b)

and the current tag. Suppress the output if either packet is missing.
Each lane has a finite alphabet. The last packet reaches lane j at
time D+j with the exact pair at depth j of the ordinary diagonal.
Only lanes 0 through D−1 see it. `through`, `lastWord` and `aperture`
prove these statements. This is an unbounded number of lanes across
all possible inputs.

Three Boolean signals travel west one cell each tick. A local
emission at lane j on the final tag returns at D+2j. No lane needs
to know j.

* Occupancy returns from every lane whose final pair contains a one.
* A pilot starts with the capture and traverses alternate links in two
  and three ticks. Test coincidence with the final tag on even lanes.
  It occurs only at `j=2D/3`, which is a power of two for every capture.
* Completion returns from the unique lane whose first packet is also
  the last. It arrives at `3D−2`.

These are `received`, `anchor` and `done`. The alternating links
can be a fixed period-two background. All long delays arise from
propagation.

## Comparing two durations without binary conversion

Write H for the last occupied lane. The tag at the origin starts a
three-color clock. Sample that color on the pilot coincidence echo
and start a second copy. Whenever an occupied echo arrives, save
the second color. At completion report if the two colors agree.

The clocks use a mirror pulse delayed three ticks on each outward
link. Two ticks after startup launch a unit-speed signal. Reflect on
meeting the mirror and immediately relaunch on each return. An
outward trip starting at `2b` meets the mirror at position b at tick
`3b`, and gets home at `4b`. Thus the origin sees a pulse at
2,4,8,… . Incrementing a three-state wheel on these pulses yields
`floor(log₂ elapsed) mod 3`. The formal circuit in `drum`, `dial`
starts on a single Boolean trigger. `travel`, `returns` and `readout`
prove the behavior.

The first color is sampled at elapsed `2·(2D/3)`. The second is
last sampled at elapsed `2·(H−2D/3)`. The leading power of two in H
is `2D/3`. The equality test therefore checks the spacing of its
first two high bits modulo three. No arithmetic on H, word length,
or source program enters this gate. The equivalence holds on genuine
visits. See `report`, `matchGap` and `trueVisit`.

## How the clock continues

Count ticks since the last tagged input at the origin, and save this
count whenever an occupancy echo arrives. The saved count is exactly
2H at completion (`timed`). Both counters are bounded by elapsed
time (`limits`). The timing control uses H to recover the physical
command duration and the next scheduled wait as in the equal-length
protocol. It subtracts the time already spent awaiting echoes.
This arithmetic remains external, and no runtime bound for computing
it on specific hardware is assumed.

The completion latency after the last sample is `2(D−1)`. On a full
eight-phase table every next capture starts more than one current
epoch after completion (`slack`). The reduced wait still sees its
first three-times-power-of-two cue at exactly the desired length.
`Reach` describes the resulting rounds. Only the origin delay,
current raw pairs, and local line outputs determine transitions.
The time and size fields of `Round` specify the sample interval.
`allVisits` and `onlyVisits` match reachable rounds to genuine
commands in both directions. `genuine` gives the exact sole alarm
time for a terminal launch, including return latency.

## Reproduce the signal checks

```sh
python -m research track_lyric_echo
python -m research track_lyric_echo --rules 1 --through 290368
python -m unittest discover -s tests -p 'test_track_lyric_echo.py'
```

The script checks the raw orbit of each small ordinary panel. It
packs each lane's successive packets in bits to accelerate the
simulation. The tests compare this packing with a literal local
implementation on every pair word up to length five. The sparse
mirror implementation advances individual pulses and checks all
40,000 initial wheel phases.

| Sole rule | Last sample | D | Last occupied echo after tag | Completion | Colors | Alarm |
|---|---:|---:|---:|---:|---|---|
| 0 | 34,880 | 24,576 | 35,778 | 84,030 | 0,2 | no |
| 0 | 265,792 | 196,608 | 266,690 | 659,006 | 0,0 | yes |
| 1 | 35,904 | 24,576 | 36,802 | 85,054 | 0,2 | no |
| 1 | 290,368 | 196,608 | 291,266 | 683,582 | 0,2 | no |

These toy controls start the line independently on each capture.
The second zero-rule capture starts at tick 69,185, before the first
answer at 84,030. A one-rule table of width one falls outside the
proved feedback margin. The second one-rule high capture starts
after the first reply. Neither example is a universal computation.
