# A running OR and its complete sequence of selected highs

The original five cyclic tag rules are `10000, 00100, 01000, 0, 00110`.
Use the [finite NAND compiler](../../../Rule30/ForwardLoomBobbinExactResult.lean)
on two bits `p,q` and a word `s` of any length. Its output is
`(p AND q) OR any(s)`. The FIFO empties exactly when this is true.

[The main theorem](../../../Rule30/BobbinStationFoldResult.lean) places
the following events on one unmodified Rule 30 orbit. A crossing means
a recurrence of a fixed leading block, displaced to the east.

1. A simultaneous bank of as many records as there are letters in `s`
   occupies sites that were blank at initialization.
2. The next crossing presents all input bits. The following crossing
   presents every NAND result in order.
3. One stationary 279-site detector fires at a later crossing if and only
   if the FIFO empties. No earlier tick can fire it.

Each physical sample identifies a real high in the source, including
its phase and the exact appended word. A zero sample selects phase 1,
which writes `00100`. A one selects phase 3, which writes `0`.
[The ordered sampling plan](../../../Rule30/BobbinStationFoldPlan.lean)
depends only on dimensions and crossing numbers.
[The trace proof](../../../Rule30/BobbinStationFoldTrace.lean) covers
every logical input and gate. It omits intervening FIFO commands.
The physical orbit needs no external queue, reader feedback or changes
to its initial program.

## What the cells do

Let `L` be the word length and `R(i) = 7616 + 1360i`. Sites in the table
are relative to the current crossing. The two operands appear at site 1
at ticks 8 and 552. The first NAND appears there at 5992. The initial
flag is `p AND q`. Each record updates the flag from `b` to `c = b OR d`
for its own bit `d`.

| Local tick | Site | Observed value |
| --- | --- | --- |
| `R(i)` | −272 | `NOT d` |
| `R(i)+272` | 0 | `d` |
| `R(i)+824` | 1 | `c` |
| `R(i)+1088` | 6 | `NOT c` |
| `R(L)−264` | 1 | Final positive flag |

The [all-tick proof](../../../Rule30/BobbinStationFoldLoop.lean)
places the stationary detector on sites −272 through 6. At the
designated crossing its local reports are exactly 6256 if the pair is
`11`, each `R(i)` with `b = 0, d = 1`, and each `R(i)+816` with
`c = 1`. Multiple reports are possible. An all-zero word with pair
`00` stays silent forever.

For `m ≥ R(L)+335`, take `P = 2^m`. At crossing `k` the tick offset is
`kP` and the spatial offset is `(k−n)P` with observer crossing `n`.
At local tick `R(L)` the local record sites are
`1360(L−i)−272`. For fixed operands their joint values distinguish
all words of length `L`. The code can mix earlier bits into later
records. Every crossing repeats the same finite computation.
The word length is set at initialization and the number of independent
records does not grow during a fixed run. This is a finite circuit
family, with neither a universal source nor autonomous program revision.

## Diagnostic writes

[Change any subset](../../../Rule30/BobbinStationFoldChange.lean)
simultaneously at storage in a separate copy. The first changed index
`i` flips both its data sample and its complemented sample in every
later crossing. If the incoming flag there was zero, the change also
reverses that index's report at the observer crossing.
[All earlier checks agree](../../../Rule30/BobbinStationFoldMask.lean).
[Distinct edit masks](../../../Rule30/BobbinStationFoldRank.lean)
produce distinct data streams at absolute site 0. Later damaged signals
need not form a valid execution of any other program.

## Reproduce from the repository root

```sh
lake build Rule30.BobbinStationFoldResult
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_station_fold.py' -v
python3 -m research.bobbin.station_fold.bobbin_station_fold 0000 --mask 0101
python3 -m research.bobbin.station_fold.bobbin_station_fold 1 --source
```

The first example stores `1001` at local sites 5168, 3808, 2448 and 1088.
The diagnostic copy first reports at local tick 8976 of the observer
crossing. The unmodified run stays silent. The script computes the
forward crossing gap by the [finite period identity](../../../Rule30/BobbinStationFlight.lean)
and checks each inverse step by a forward Rule 30 update.
The optional independent FIFO replay for `00 1` first empties at
command 2608509875908748929097035. Its compressed cost still grows
quickly, so use short words.
