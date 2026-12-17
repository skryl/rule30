# A one-bit alarm for every register depth

The alarm asks just whether one raw Rule 30 cell is high. Its site
is a fixed function of the date. The same path works for every
input length and every first nonzero position. On the
[one-marker register](../stream/README.md), the all-zero input gives
no reports. Any literal one gives arbitrarily late reports. The
timing of the first nonempty pair identifies a neighboring pair of
slots. The two raw readings distinguish the slots.

The path jumps between prescribed sites. It follows the expanding
right edge on average and uses the date to choose when to inspect
each depth. This tests a nonzero input. There is no universal source
program here.

## Replay

```sh
python3 -m research penta_toll_swift_scan 00001 --direct --flip-at 70
python3 -m research penta_toll_swift_scan 0001 --direct --flip-at 99
python3 -m research penta_toll_swift_scan --seven
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_scan.py' -v
```

The first input bit occupies site 0, the next site −1, and so on.
Site 3 holds the marker. The regular replay uses exact returns of
the moving prefix. `--direct` independently takes every tick through
the last requested epoch. Use small values of `--last` for that
option since the dates double. `--flip-at` makes a separate
diagnostic at the chosen date on the leading nonzero slot. The tests
include independently evolved full light cones and exhaustive checks
of all initial blocks through eleven cells.

## A local calculation

For any initial row, alternate sites `i` and `i+1` for `2m+2`
ticks starting at site `i`. Every reading is low if and only if the
initial interval from `i−2m` through `i+2m+2` is all zero.
No assumptions are needed about the exterior.

The first two low readings force the initial cells at `i, i+1, i+2`
to be low. If an interval of at least three cells is low at two
dates two ticks apart, the two-tick update forces two additional
zeros on each side at the earlier date. Applying this to the
overlapping tests proves the [full equivalence](../../../Rule30/PentaTollSwiftWakeScan.lean).

## The date-only path

At `T = 2^e` for `e ≥ 3`, put `m = floor((e−3)/4)`. Alternate sites
`T−2m` and `T−2m+1` for `2m+2` ticks. On every other date `t`
read `t+4`, just outside the right edge. This is one path independent
of the input, previous readings and any diagnostic date.

The initial interval of the local calculation is now the cells from
`T−4m` through `T+2` at tick `T`. Rule 30 has restored them from
the literal input and two blank cells. Thus each epoch has at least
one report exactly when some slot from 0 through `4m` was nonzero.
See [the positions and restoration](../../../Rule30/PentaTollSwiftWakeScanPath.lean)
and [the input and late-report theorem](../../../Rule30/PentaTollSwiftWakeScanInput.lean).

## Timing and sensitivity

Suppose the first high input is in slot `k`. Put `r = ceil(k/4)`.
The first nonempty two-tick pair begins at

```text
P(k) = 2^(4r+3) + 2 (ceil(k/2) − r).
```

| First nonzero slot | Pair starts | Possible readings |
| --- | --- | --- |
| 0 | 8 | 11 |
| 1 | 128 | 01 or 10 |
| 2 | 128 | 11 |
| 3 | 130 | 01 or 10 |
| 4 | 130 | 11 |

At any earlier date, reversing only the transmitted bit on that
ray changes this result. The pair becomes `00` for an even slot.
For an odd slot the two samples become equal. No earlier report is
created. In each stretch of `floor((k+4)/2)` consecutive stations
ending before the report, the transmitted bit actually changes at
least once and controls a same-site return two ticks later.

A change starting from the marker alone has the opposite effect.
At date `s`, change the cell at site `s−k`. Every epoch starting
at or after `s` whose prefix includes `k` now reports, even if the
comparison has arbitrary additional changes farther west. See
[the all-depth sensitivity proof](../../../Rule30/PentaTollSwiftWakeScanChange.lean),
[the timing and pair code](../../../Rule30/PentaTollSwiftWakeScanTime.lean)
and [the intermediate transmissions](../../../Rule30/PentaTollSwiftWakeScanCausal.lean).

## A generated result chooses the first report

For the [seven-cell counter inputs](../reach/README.md), use the
same path with a fixed translation. At tick `t` take the original
site for date `t+3` and subtract three. The ordinary and comparison
runs use this identical translation. The earlier three-cell test
and this one-bit test have different reporting conditions.

| Seed at sites −3 through 3 | Site −1 after one tick | First two high readings |
| --- | --- | --- |
| `1101111` | 0 | Never |
| `1100111` | 1 | 5 and 6 |
| `1101111` with only that generated zero reversed | 1 | 125 and 126 |

The last two runs produce at least one high in each later epoch.
The [translated alarm proof](../../../Rule30/PentaTollSwiftWakeScanProbe.lean)
also excludes earlier and intervening false starts.
