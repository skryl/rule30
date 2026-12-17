# Equal sample counts on opposite outcomes

The [stationary receiver](../station/README.md) can use the **same
number of fresh raw pairs** to accept a halted run and reject a still
live visit on a run that never halts. In the two cases the countdown
is zero. No earlier data are retained. All the pairs in both
observations arrive strictly after both original command launches.

The physical input is still the unmodified ordinary Queue. The alert
is a fixed test on the depth recovered from a variable length block.
Computing that depth and scheduling the blocks remain external work.
This does not supply a fixed finite local word on Rule 30 itself.

Import `Rule30.TrackLyricWestProbeContrast`. Names here are relative
to `Rule30.TrackLyric.West.Probe.Sync`. The new listener is checked
for both full compilers in `fixed` and `twin`.

## One countdown, one fresh block

Let P be the fixed Queue period, N the initial tape length and C the
maximum of 1 and the longest appendant length. The site-zero length
survey ends by `12P·8^N`. Start the first countdown at that tick.
The fixed first production in the universal installations determines
the first noninitial physical opening from N alone.

For a genuine positive command number k and its physical launch t set

    E = N + 1 + C k
    A = P · 8^E
    T = A + t
    D = 3A / 4.

These equations describe the visits proved by `every`. During live
operation the clock receives the preceding reply as its delay. It
ignores arrivals until the first remaining value of the form
`3·2^j`, then takes the next pair at every raw tick through zero.
The first such value is exactly D (`trigger`, `silence`, `between`,
`full`). The capture is strictly after T−D and includes T.
At expiration the state consists of zero and this block alone. Each
new wait clears the block. Its length depends only on N and k for
this fixed table. No command count or absolute time enters the test.

The schedule is deliberately generous. `E ≥ n+1` for the current end
address n. The inequality `8t ≤ A` ensures that the captured portion
of the observed diagonal spans the true western edge. This costs
potentially enormous raw times. Since the true launch satisfies
`P·8^n < 2t` and both N and k are at most n, `T = O(t^(C+1))`
for a fixed installation. The exponent can be very large in the
universal cases.

## A spacing test

Compute H, the last nonblank depth of the recovered two-column
diagonal, as in [the stationary receiver](../station/README.md).
Write H in binary. **Report on a gap divisible by three between the
first two one-bits from the high end.** The gap is their index
difference. No threshold, source table, command number or recovered
symbol enters this particular test (`positiveBit`, `localStop`).

Indeed, H is exactly

    (P/2)·(8^E + h) + 1,

where h is the ordinary queue rank obtained from the western edge.
The leading bit comes from `8^E`. The next comes from h. On empty,
`8^n ≤ h < 2·8^n`. On live, `8^n/2 < h < 8^n`. Since P/2 is a
power of two, these give separations `3(E−n)` and `3(E−n)+1`,
respectively (`separation`, `coordinate`, `measurement`).
The high bits are those of a derived integer, not raw pulse dates.

On live, twice the top power of two in H equals A. Removing that
power, subtracting one and dividing by P/2 recovers h. The ordinary
rank decoder gets the physical command duration d. Return the delay
`A·(8^C−1)+d` and discard all previous measurements. The exact
identity tying this delay to the next visit is `advance`.

## Why the measured word matters

`distinction` applies to any two equal-length true-first tapes on the
eight-phase table with opposite termination outcomes. At the first
run's terminal command, the two words have equal length and give
opposite decisions. In both cases the sample window begins after
both original launches. The second run is still live at that command.

`opposite` proves such pairs exist among genuine CM2 inputs. For every
Y, some j in {Y,Y+1} gives `Two.CM.example3` a terminating start
`(0,1,j)` and a forever-running start `(0,0,j+1)` of identical
compiled length. The proof uses the dyadic ranks of the packed
universal counters. `necessary` rules out substituting a function of
N, k and D for the observed gap in this protocol. A clock retaining
the true launch times or discarded portions of the history has
additional information. The argument does not exclude such clocks.

## Physical controls

```sh
python -m research track_lyric_sync
python -m research track_lyric_sync --rules 1 --through 290368
python -m unittest discover -s tests -p 'test_track_lyric_sync.py'
```

Both replay programs have P = 64, input 1 and C = 1. The script
samples the actual cells at 0 and 1 throughout one unedited orbit.
It checks the source only after the stationary decisions have been
made. These small ordinary tables illustrate the measurement. The
matched full CM2 examples above are Lean proofs.

| Sole rule | Raw capture ticks | Pair count | H | Gap | Report | Next delay |
|---|---|---:|---:|---:|---|---:|
| 0 | 10,305–34,880 | 24,576 | 17,889 | 4 | no | 230,912 |
| 0 | 69,185–265,792 | 196,608 | 133,345 | 6 | yes | stop |
| 1 | 11,329–35,904 | 24,576 | 18,401 | 4 | no | 254,464 |
| 1 | 93,761–290,368 | 196,608 | 145,633 | 4 | no | 2,035,712 |

The zero rule empties at the true tick 3,648. The one rule rewrites
the singleton one forever. Both second observations use 196,608
pairs, disjoint from their first observations.
