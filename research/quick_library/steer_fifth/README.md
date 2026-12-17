# A five-tick clock receives a NOR result from any distance

Use the fixed background `00111`, with its first zero at site 0.
Leave the western half-line and sites 0 and 1 untouched. Choose
**any** bits from site 2 eastward. The detector is simply two
consecutive lows at site 0. Every run here is plain Rule 30 from
one initial row.

The receiver can listen for an arbitrarily long time. It also has
a precise limitation. It stays silent forever **if and only if the
entire east is the background**. Even an unrelated discrepancy in
the east eventually trips it. A tag computation would need a way
to keep its ordinary traffic from reaching the detector.

## The clock and a gate

The visits are five ticks apart. While site 2 is high on each
visit, the western background and sites 0 and 1 return intact.
The trace at site 0 repeats `01101`. On the first low visit it
instead reads `01100`. This is the first time two adjacent lows
appear, even allowing starts between visits.

For a gate, choose a distance parameter `k ≥ 0` and let `j = 5k+4`.
Use the background everywhere west of `j`. At sites `j` through
`j+4` put the five bits **0, 1, a, b, 1** in that order. Every site
farther east is free. The actual bit at site 0 on tick `15k+19` is
**NOR(a,b)**.

| Inputs | First low at site 2 on a visit | First double low starts at site 0 | Site 0 at tick 15k+19 |
|---|---:|---:|---:|
| 00 | 15k+20 | 15k+23 | 1 |
| 01, 10 or 11 | 15k+15 | 15k+18 | 0 |

The NOR read uses a specified date. An undated double-low detector
will ultimately fire on either branch. [Lean proves both dates and
the gate output](../../../Rule30/QuickLibrarySteerFifthNor.lean).

## How an arbitrary discrepancy travels

Let `j ≥ 2` be the first site differing from the background. A
[five-tick transition](../../../Rule30/QuickLibrarySteerFifthFront.lean)
bounds the new first discrepancy using only the nearest cells.
Four residues have predictable arrival times. In the fifth
residue, higher cells can select between four dates.

| Initial j | Change in j after five ticks | First low visit number, starting from zero |
|---|---|---|
| 5k | −2 | 3k−1 |
| 5k+1 | −3 | 3k−1 |
| 5k+2 | −1 or −2 | 3k |
| 5k+3 | −1 | 3k+1 |
| 5k+4 | −2, +1, +2, +3 or +4 | 3k+1, 3k+3, 3k+4 or 3k+5 |

The eastward moves in the last row take the discrepancy out of
that residue. The quantity `j + 8` for residue 4 and `j` otherwise
strictly decreases until the discrepancy reaches site 2. Thus a
changed bit at `5k+2` with the lower sites intact and an arbitrary
tail always starts the alarm at tick `15k+3`. The [delay and
silence proof](../../../Rule30/QuickLibrarySteerFifthDelay.lean) uses the
[clock restoration](../../../Rule30/QuickLibrarySteerFifthClock.lean) and
[all-tick alarm](../../../Rule30/QuickLibrarySteerFifthAlarm.lean).

## Reproduce

```sh
python -m research quick_library_steer_fifth --site 5002
python -m research quick_library_steer_fifth --quiet
python -c 'from research.quick_library.steer_fifth.quick_library_steer_fifth import nor; print(nor(1000, 0, 0))'
python -m unittest discover -s tests -p test_quick_library_steer_fifth.py
lake build Rule30.QuickLibrarySteerFifthNor
```

The first command samples every tick at site 0. With the first changed
site at 5002, the first low visit occurs at tick 15000 and the first
double low starts at tick 15003. The optional `--suffix` gives further
bits east of the changed site. The continuation after that suffix is
the same fixed background.
