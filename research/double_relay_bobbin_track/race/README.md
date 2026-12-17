# A two-tick comparison and a two-input collision

Watch physical site 0 every tick. Report the first `10` in that column.
This gives an unbounded comparison with no clock input and a two-bit
AND whose inputs remain individually editable during the approach.

## Comparison

Take two nonnegative integers `u,v`. Put a fixed alternating half-line
(high on even sites) through `-4u-4`, then a blank gap up to the high
at `4v+4`. Everything east of this high is unrestricted. The falling
edge occurs exactly when `v ≤ u`. On success its first two samples
are at ticks `4v+5,4v+6`. The immediately preceding bit at tick
`4v+4` is 1 for strict inequality and 0 for equality. This last test
uses the **first** falling edge; later occurrences are irrelevant.

The proof uses the advancing alternating half-line in
[Seven Shore](../../compass_bell/seven_shore/README.md). For general endpoint
positions `-2n,2m` with `m>0`, the rule is `n=m` or `n≥m+2`.
The missed case `n=m+1` explains the factor of four. In both negative
cases the whole observed column is zero for `2 min(n,m)` ticks and
high forever afterwards. There is no cutoff on the negative proof.

## Two independent input sites

For `m≥1` leave the same alternating medium strictly west of `-2m`.
Place bits `b,c` at `-2m,+2m`, zeros between them, then two more zeros
and an arbitrary suffix. Changing either bit changes just that cell.

| b | c | Column 0 |
|---|---|---|
| 0 | 0 | low for 2m+2 ticks, then permanently high |
| 0 | 1 | low for 2m ticks, then permanently high |
| 1 | 0 | low for 2m ticks, then permanently high |
| 1 | 1 | first 10 at ticks 2m+1 and 2m+2 |

Both `00` and `11` inputs show both single bit values, so an
occurrence test on one sample cannot distinguish them. In the `c=1`
case even the two zeros following the input are unnecessary.

At tick `2i`, for any `i<m`, the bits are present at physical sites
`±2(m-i)`. Erasing either one there on the active run prevents a hit
forever. Starting dormant, write a left value at tick `2i` and a right
value at tick `2(i+j)` with `i+j<m`. The hit occurs exactly when both
values are high, with the original first time. At `m=20` these writes
can be made at tick 8 site −32 and tick 34 site +6. The falling edge
completes at tick 42. These are intervention tests. In the ordinary
gate and comparison no edits occur.

The two inputs can thus be carried to a stationary coincidence detector
over an arbitrarily long gap. The half-line ultimately locks the site.
This construction alone gives neither repeated use nor a connection
from a generated tag command.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietSpareFlightTime
python -m research double_relay_bobbin_track_race
python -m unittest discover -s tests -p test_double_relay_bobbin_track_race.py
```

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race`.
See `Across.test`, `compare`, `read`, `gate`, `active`, `safe`, `minimal`,
`Flight.reach`, `active_edit`, `east_edit`, `separated` and `separated_first`.
The replay samples ordinary Rule 30 rows, with finite negative checks.
The Lean results cover all future times and arbitrary suffixes.
