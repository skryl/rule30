# Commands completed while a packet travels

The [Canal](../overview/README.md) header has four data cells, 1101.
Read them as raw appendants of lengths 1 and 3. These lengths are
fixed parameters of the moving Queue reader. The program is now
**1, 101**, with a one at phase 1 marked. The physical row and
stationary 01 detector are unchanged.

On input 1 the first command generates the first marked symbol,
at tick 196. The written value still controls the eventual detector
result, with the same single-site diagnostic. On the empty and
zero inputs the detector remains silent forever.

The positive input now runs indefinitely. Both appendants start and
end with one, and neither contains consecutive zeros. The evolving
tape stays nonempty, ends in one and never has consecutive zeros.
Its head can be zero.
Every two successive commands include a nonempty append.

| Commands completed | Next tape | Ordinary tick |
| --- | --- | --- |
| 0 | 1 | 0 |
| 1 | 1 | 196 |
| 2 | 101 | 108,260 |
| 3 | 011 | 894,948 |
| 4 | 11 | 901,092 |

At separation n, the first stationary alarm occurs at 1,142 + 129n.
Only the position of the same finite patch changes. Each moving
command duration stays fixed as n varies. Thus **arbitrarily many
actual command intervals, including arbitrarily many writes, finish
before the first stationary alarm**. No future command durations
are needed to build the row for a fixed n.

This gives unbounded activity after the first source mark. Once the
packet has formed it survives arbitrary changes beyond its sixteen
cells. The result leaves open detection of a first source mark
after unboundedly many earlier unmarked commands.

Import [WatchHeadCanalVisits](../../../Rule30/WatchHeadCanalVisits.lean).
The main statements in Sentry.Canal.Stream are `generated`, `exact`,
`Visit.actual`, `Visit.relocate`, `writes` and `unbounded`.
Run `python -m research watch_head_canal_stream 6` to compute Queue ages
and the least separation for a given prefix. That calculation is
algebraic. The separate Canal replay checks the physical writing
and packet trajectories.
