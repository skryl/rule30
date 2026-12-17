# A generated signal survives the loss of its first wake

One Rule 30 receiver gives the correct [two-bit equality verdict](../equal/README.md)
when either the generated high's earlier influence to the west or
its naturally recurring high survives. Remove both and the verdict
reverses. Lean verifies all thirteen trajectories, including every
reading of the stationary alarm from initialization.

The ordinary program is `[1, 1, 001, 01, 00]`. Every two-bit input
uses the canonical Veil encoder. Input `00` drains without generating
a head. The other three inputs generate a high at command 2. No
changes are made during an ordinary run.

| Input | Generated high at tick, site | Echo at tick, site | Sites changed by removing the wake only |
|---|---|---|---|
| 01 | 3,800 at 5,312,948 | 5,848 at 5,314,996 | 1,265 |
| 10 | 2,776 at 5,311,924 | 4,824 at 5,313,972 | 1,240 |
| 11 | 27,352 at 5,336,500 | 29,400 at 5,338,548 | 1,300 |

## What a missed release means

Call the generated high's spacetime point `(u, i)`. Let Rule 30 run
normally for another 2,048 ticks. Its rightmost affected site is then
`a = i + 2048`. At that tick the signal consists of two parts.

* The **wake** is the effect of the earlier high strictly to the west
  of a. It fits inside the 4,096 sites from `i − 2048` through `a − 1`.
* The **echo** is the original orbit's high at a. It recurs on the
  same eastbound ray. Everything east of a is independent of the high.

For the wake-loss experiment, take the ordinary orbit up to the echo
tick. Within the wake only, replace each cell by what it would have
been had the original high been absent. The replay computes those
replacement values from an auxiliary trajectory. **The echo and all
sites east of it remain untouched.** Removing the echo separately
requires just one cell change.

This is a precisely defined diagnostic intervention. The model does
not assume that arbitrary physical damage erases the wake this way.
There is no external reinsertion of the later high.

## What the stationary clock reports

Observe two consecutive zeros at site 2. Every positive branch has
its first pair ending at tick 10,784,175, also the first missed high
of its 11-tick heartbeat. Every other branch retains that clock forever.

| Input | Keep both | Wake only | Echo only | Neither |
|---|---|---|---|---|
| 00 | Alarm | — | — | — |
| 01 | Quiet | Quiet | Quiet | Alarm |
| 10 | Quiet | Quiet | Quiet | Alarm |
| 11 | Alarm | Alarm | Alarm | Quiet |

The [support proof](../../../Rule30/FlareEchoCut.lean) justifies the partition.
[Retry.repair](../../../Rule30/PentaEqualLoss.lean) shows that after removing
the wake, changing only the surviving high reverses the alarm.
[Retry.redundant](../../../Rule30/PentaEqualRetry.lean) gives all four outcomes
for each active source. [Packed checkpoints](../../../Rule30/PentaEqualRetryCompute.lean)
discharge the physical calculations using kernel reflexivity. The
[stationary movie theorem](../../../Rule30/FlareEchoFilm.lean) includes all
samples before the diagnostic edit.

## What repeats indefinitely

The entire suffix starting at `x = 5309148 + t` repeats after 2,048
ticks and 2,048 sites of eastward motion. On the boundary ray the bit
inverts after 1,024 ticks. Its [exact eventual period](../../../Rule30/PentaEqualPeriod.lean)
is 2,048. [Every generated high](../../../Rule30/PentaEqualClock.lean) has
infinitely many copies. Every block of 143 successive copies visits
all clock phases modulo 143.

A high on this ray already occurs one period **before** command 2.
Repetition by itself therefore cannot signal that the program halted.
The proven receiver handles the first wake and first echo at one
selected appointment. A guarantee that arbitrarily late copies can
still reach an indefinitely armed receiver remains open.

## Reproduce

```sh
lake build Rule30.PentaEqualPeriod Rule30.PentaEqualLoss
make orbit_fast
python -m research penta_equal_retry --search 600000 --installed
python -m unittest discover -s tests -p test_penta_equal_retry.py
```

The raw AVX replay makes the actual spatial edits on the later tick.
It found 25 qualifying appointments through tick 600,000. The installed
receiver uses the first, tick 165,904. Its fixed western patch starts
at 3,871,300. The 38 variable source cells start at 5,309,139.
The replay checks the complete western aperture at 5,309,137 in all
thirteen experiments. The propagation theorem gives the later alarm
time. Selecting a successful appointment across the finite truth table
still involves external search.
