# Canal Harvest

A stationary report can be correct and arrive within 244 ticks of an
arbitrarily late generated mark even when changing the mark has no
effect on that report. This example separates timing from causal
detection. The earlier unmarked write controls the pulse.

Choose `m ≥ 0`, a raw program bit `p`, and a two-bit input `ab`.
Use the cyclic program

```text
(p, ε, 001 followed by 5m+2 zeros, ε, ε)
```

Mark phase 3 on an occupied 1. The shape is `[1,0,5m+5,0,0]`.
The physical header at tick seven reads `p001` followed by zeros.
The three independent [Wire](../wire/README.md) cells still
hold `p`, `a`, and `b`.

## Commands

If either `p` or `a` is zero, the tape empties within three
commands and the stationary detector stays silent forever.
Otherwise the tape progresses through three generations of writing.

| Commands completed | Phase | Tape |
|---:|---:|---|
| 0 | 0 | 1b |
| 1 | 1 | b1 |
| 2 | 2 | 1 |
| 3 | 3 | 001 followed by 5m+2 zeros |
| 5 | 0 | 1 followed by 5m+2 zeros |
| 6 | 1 | 5m+2 zeros followed by 1 |
| 8 | 3 | 5m zeros followed by 1 |
| 8+5m | 3 | 1 |

The first mark is after exactly `8+5m` genuine raw commands.
The complete path uses the same period-eight moving clock as Wire.

## Placement and timing

For all eight choices of the three switches use the same placement
at each width. Set

```python
k = 8+5*m
scale = 1 << (3*k)
n = (56*scale-1912350)//129+1
```

Install the original Wire patch at station `n`. The integer `m`
enters the raw reader's shape and the start position of the patch.
The additional header zeros already lie in the blank upper tail.
The two positive mark times are `56*scale−312−128b`. The detector
reads `01` at fixed sites 0 and 1 on every tick. It first reports at
`1912038−13b+129n`. The lag is positive and at most 244 ticks.
For every multiple of 14 as the width parameter, the two lags are
exactly 115 and 230 ticks.

| m | Input | First mark | First report | Lag |
|---:|---|---:|---:|---:|
| 0 | 10 | 939,523,784 | 939,523,899 | 115 |
| 0 | 11 | 939,523,656 | 939,523,886 | 230 |

## The decisive interventions

At the start of the third command, flip its generated 1 on the
actual moving tap. This is tick 3,272 on input `10` or 3,144 on
`11`. That command is unmarked. The change suppresses the report
forever and excludes every marked parse at the intact final launch.

Instead flip the actual mark at the final launch. This too excludes
every marked parse on the edited row. The stationary detector
still reports at exactly the same time. Indeed, any change at or
above that final tap leaves the first report unchanged. The site
lies beyond the detector's remaining light cone.

The program family has unboundedly many earlier commands. The
placement grows exponentially with the width. The proof explains
why even exact fixed-lag agreement across infinitely many widths
does not provide an intrinsic detector of the late marks.

## Verification

Import `Rule30.WatchHeadCanalHarvestResult` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest`.
Theorem `works` covers all eight inputs. Use `timed` for the raw
path, `constant` for the infinite fixed-lag subfamily, `positive`
for both interventions and `committed` for arbitrary late changes.

The replay computes the source, the actual header and early packed
strip. It uses the proved relay delay without allocating the
exponentially translated row.

```sh
python -m research watch_head_canal_harvest 0 110
python -m research watch_head_canal_harvest 14 111
python -m research watch_head_canal_harvest 13 010
```
