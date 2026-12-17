# Two simultaneous cells on the Pitch return arm

Pitch's halt report sends two highs five blocks apart. The [wire](../pitch_wire/README.md)
carries these and the ordinary generated data in one stream. A fold near
site zero lets a single test of two wire cells there detect a halt at an
ordinary tick. The wire and the clock remain auxiliary. The sender uses
Rule 30 with inputs from this wire. This proves a local alarm for that
coupled system. A single unmodified Rule 30 orbit is still open.

## Load the initial data on the same line

Write `P = 21D` and `T = PN − 9`. Initially the only possible highs on
the return arm are at indices `Pj` for `j < N`, with the supplied bits.
At every tick an existing bit moves from index `n` to `n−1`. Newly
returned bits enter at `T`. A positive selected tap in source block
`k` reaches this point at time `9 + Pk`. Nothing from the initial
input passes through it.

At time `39m` the contact at `−18m−1` reads index `−18m`.
It stays low unless `m = Dj`. On that grid the first `N` slots read
the preload and later slots read the selected sample from block `j−N`.
The slot filter then admits eligible values. Lean's `Train.loadedValue`,
`Train.watch` and `Coil.sameState` use the same shift state throughout.

## Fold the first five periods

Write `B = T − 5P`. For `D ≥ 3` and `N ≥ 6` we have `B ≥ 1`.
Give the arm index `n ≤ T` the following physical coordinate.

```
n > B    min(T−n, n−B)
n ≤ B    min(B−n, n−1)
```

Both `T` and `B` now lie at site zero. Each move is local, the
two folds need at most four wire cells per site, and every input
contact keeps its original coordinate. The arm stores no extra copies.
After `5P` ticks the bit at `B` equals the bit at `T` five periods
earlier. To avoid a false alarm during startup, the final five input
slots must be blank. Pitch's actual alphabet provides these blanks.
For example, with `N = 6`, an invalid preload `010000` and a single high
in block 0 would cause a spurious coincidence at tick 9.

The instantaneous test is the conjunction of the two bits at site zero.
In `Rule30.Penta.Pitch.Wire.Train.Coil`, `stamp` identifies **every**
high tick as `9 + P(Dj + 9)` for a flagged slot `j`.
`atZero`, `universal` and `repeated` specialize to the fixed universal
machine. The alarm occurs iff the encoded machine terminates, in which
case it recurs arbitrarily late. Ordinary traffic and the full valid
preload on a nonterminating input never set the alarm.

## Replay

```
python -m research penta_pitch_coil
python -m research penta_pitch_coil --diagnostic 3 100000 1000010000001
python -m unittest discover -s tests -p test_penta_pitch_coil.py
```

The default run obtains the first 20 samples of a real marked `R=6`
slot using the two fast runners. The diagnostic mask admits source
blocks 4, 9 and 19. At site zero the first lane rises at ticks 10089,
22689 and 47889. The delayed lane rises at 22689, 35289 and 60489.
Only tick **22689** has both high. The readout lists contact blocks
before the slot filter. This is an isolated wire test on measured
samples, with `100000` as initial data. The unbounded coupled result
is the Lean theorem. The diagnostic mode accepts arbitrary sample
strings and preloads, including invalid ones to test startup failure.
