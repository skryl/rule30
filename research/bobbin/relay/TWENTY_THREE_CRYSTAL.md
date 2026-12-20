# A stationary countdown from a 48-tick carrier

An ordinary Rule 30 orbit can expose the first missing high at
**site 0, time 539 + 984m** for any initial natural number `m`.
With the input patch absent the same site gives a high on this
schedule forever. Every seed shares the same periodic exteriors.
The measured statement is about this sampling clock. Other ticks
can have different values.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal 6
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three_crystal.py'
```

The example reports six highs and a low at tick 6443. It also runs
the unchanged background and a finite control with one fewer pulse.
Both controls remain high through tick 6443. Only the unchanged
background has the all-time guarantee. The finite control can
depart later.

## One orbit, three scales

A ray `r` in the tape coordinates passes through physical site
`t−r` at tick `t`, before translating the sensor to zero. A
boundary trit records the two bits just to the east. The incoming
trace is `Q^(4i+b) F`, where

- `Q = 200212201220` is the twelve-tick pulse,
- `F = 20020201222121222012201220` is the extended end marker, and
- `b` is a single extra pulse.

The 717-ray entry consumes 444 ticks. Its output carrier is
`T = 201221200212221212222021212212122121221202021222`.
The output contains `i` complete copies of T plus two more copies
whose last trit is omitted when `b=1`. The next trit is 1.
This is one tick earlier with the extra input pulse.

The 82-ray record `0xe1d7b39e3e77a9fbcaf3`, low bit first,
restores this same representation in 54 ticks. It also supports
a third departure phase at offset 22. Eight rotated records give
a literal periodic tape of 656 rays. The entry has a 164-ray
phase offset into this field. Thus all recurrent stock is periodic
from the first ray after the entry.

After `k` visits the raw pin for candidate group index `r` is read
at the following ordinary coordinates, with the sensor translated
to zero.

| Quantity | Value |
|---|---|
| Tick | `539 + 54k + 48r` |
| Physical site | `48r − 28k` |
| If `r<i` | High |
| If `r=i` | Complement of `b` |

Taking `k=12j` and `r=7j` cancels the spatial movement exactly.
With `i=7m` and `b=1`, the first sampled low is at `j=m`.
There are no edits to the row after initialization.

## What changes at launch

Sites through +177 are identical in all direct examples. West of
the entry the period is 656. East of the entry the default wind
has period 20. The finite patch replaces only sites +178 through
`177+370+56(4i+b)`. It is computed from the pulse count and one
bit in the direct replay. This prepares a timer whose stopping date
is supplied by that count. A universality proof would still have to
cause departure exactly on halting for an unbounded computation.

## Lean proof map

All names have prefix
`Rule30/BobbinRelayRailTwentyThreeParallelFieldCrystal`.

| Module suffixes | Result |
|---|---|
| Base, `Cell`, `Transfer` | One recurring plate for the three phase offsets |
| `Path`, `Port`, `Low`, `High` | Generic finite transfer checker and two exact 717-ray entry paths |
| `Wire`, `Stock`, `Station` | Infinite recurrence, real output bits and stationary sampling |
| `Orbit`, `Eternal`, `Silence` | General two-sided histories, conversion of endless Q and silence on every sample |
| `Period` | Four-pulse invariance and literal prelaunch stock rotation |
| `Board`, `Infinite` | Common backgrounds, site-zero timer and all-high control |

The separate `LampStopCrystal` series studies all-time local
detectors. The single-pin theorem above uses scheduled samples.
