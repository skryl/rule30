# The crystal receiver

A fixed alarm can watch the [48-tick crystal](../../bobbin/relay/TWENTY_THREE_CRYSTAL.md)
that carries a countdown and an extra bit. It accepts `4i + b`
pulses followed by a terminator for any nonnegative integer `i`
and bit `b`. An infinite pulse train keeps it silent forever.
The left and right exteriors are common to every input, with
periods 656 and 20.

## What to watch

The receiver starts at site −821. Compare sites −821 and −820
to sites −773 and −772 exactly 48 ticks later. Any disagreement
reports the arrival of a finite input. The equivalent test on
one row uses 98 cells, starting at −821. Pack them with the
westernmost bit low. Iterate `x ^= (x >> 1) | (x >> 2)` 48 times
and compare the low two bits with the originals. As in the
[12-tick receiver](ECHO_STOP.md), the test is independent of
the count, payload and time.

There are no reports on the first `48i` ticks. The crystal
repeats the terminator in an unbounded series of visits. Each
visit takes 54 ticks and advances 82 rays, placing the next
clock disagreement 28 physical cells farther west. Once one
reaches the west side of the detector, left-permutivity forces a
report. Continuing farther west forces reports arbitrarily late.

To bound a witness in a replay, let
`k = ceil((561+48i−b)/28)`. At least one snapshot report
occurs from `492+54k+48i−b` through 27 ticks later. There
can be earlier reports.

## An additional scheduled bit

On `28m + b` pulses the first of the two site comparisons
at `t = 1571 + 984m` differs precisely when `b` is high.
Site −821 at `t` is high, and site −773 at `t+48` is the
complement of `b`. If `b` is low, the other comparison
differs at `t+1`. This reads the bit at a known time. Detecting
a finite ending requires no schedule and works in every phase.

The replay uses the ordinary Rule 30 runner. The 28-pulse case
first reports on tick 2,556. The 29-pulse case first reports on
tick 2,552. Both have a payload comparison at tick 2,555.

```sh
python -m research.general.lamp_stop.crystal_stop 7 --through 2700
python -m unittest tests.python.general.test_lamp_stop_crystal_stop
```

The finite lengths and payload bit in this demonstration are
supplied at installation. The detector theorems apply to any
source exposing the specified pulse train and common western
stock, including sources that decide during a run.

## Lean

* [Western clock](../../../Rule30/LampStopCrystalClock.lean)
* [Local detector and propagation](../../../Rule30/LampStopCrystalDetector.lean)
* [Recurring departures](../../../Rule30/LampStopCrystalBreak.lean)
* [All-time silence](../../../Rule30/LampStopCrystalQuiet.lean)
* [Fixed exteriors and port](../../../Rule30/LampStopCrystalInstall.lean)
* [Duration bounds and payload bit](../../../Rule30/LampStopCrystalAnswer.lean)
