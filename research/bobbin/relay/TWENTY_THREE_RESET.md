# A finite clock change reaches every memory tile

On one Rule 30 orbit, a finite initial patch eventually breaks the
[23-tick clock](TWENTY_THREE_WATCH.md) of every tile, however far away.
Every tile has the same nine-cell detector. Each first alarm tells the
phase and nominal bit at that tile. Adjacent first alarms are at least
186 ticks apart. The eastern and western periodic backgrounds stay the
same as those of the unmodified initial array.

The patch is set at initialization. The observation windows travel
one cell right per tick. The result supplies an unbounded sequence of
physical arrivals. It leaves open an intrinsic halt condition for a
running universal computation.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_reset 010 --search
python -m unittest discover -s tests/python/bobbin -p 'test_bobbin_relay_rail_twenty_three*.py'
```

The optional search uses two packed bit planes for the 46 incoming
trits, explores both possible initial bits at every new site and
identifies time rotations. At width 1280 it finds an alternating
trit sequence of 1 and 2. One more bit exposes a pair of raw cells
that alternate in opposite phases. Lean checks the exact resulting
word independently of the search. The forward replay samples the
ordinary Rule 30 evolution using AVX-512 when available.

At delay setting k = 0 the patch occupies sites 214 through 1494.
The replay also tests replacing **only** site 214. The first six
tiles start with bits 0, 1, 0, 0, 0, 0.

| Tile | First tick, full installation | First tick, only site 214 | Nominal bit on the full installation's first report |
| --- | --- | --- | --- |
| 0 | 350 | 339 | 1 |
| 1 | 661 | 661 | 1 |
| 2 | 960 | 983 | 1 |
| 3 | 1279 | 1305 | 1 |
| 4 | 1618 | 1604 | 0 |
| 5 | 1926 | 1923 | 1 |

The full installation works for all tile indices by proof. The
site-214 column is a finite experiment. A separate argument below
establishes a one-cell switch on an infinite suffix, leaving the
exact site and start of that suffix unspecified.

## How the patch works

1. [Reset.pair](../../../Rule30/BobbinRelayRailTwentyThreeReset.lean)
   checks a 1281-site word against the ordinary clock from the east
   through its entire 46-tick return. In the moving frame, its two
   westernmost cells alternate between 10 and 01.
2. [ResetRow](../../../Rule30/BobbinRelayRailTwentyThreeResetRow.lean)
   installs the same word beginning at site 299k+214. Every ray farther
   west now has a temporal period that divides a power of two. To see
   the mechanism, each new bit XORs its current value with a periodic
   stream from the previous pair. The bit can take at most two stream
   periods to return.
3. [Reset.first](../../../Rule30/BobbinRelayRailTwentyThreeResetWave.lean)
   gives a lower bound of **strictly after** 23k+186i ticks at tile i.
   If the nine cells kept their nominal trajectory forever, they would
   encode 46 distinct phases. Their power-of-two period instead forces
   tick 2 to recur at a multiple of 46. The first departure is therefore
   inevitable. The proof supplies an explicit upper bound and a time
   progression on which the same event repeats. Decoding arbitrary
   later alarms is unrestricted.
4. [Watch.extends_to](../../../Rule30/BobbinRelayRailTwentyThreeWatchWave.lean)
   shows that a window still on its clock prevents any earlier error
   reaching tiles farther west. Information crosses at most two sites
   per tick in this moving frame. Dividing 372 by two gives the
   first-arrival spacing. [Watch.chain](../../../Rule30/BobbinRelayRailTwentyThreeWatchChain.lean)
   applies the same argument to the earlier finite-gap switch.

## A single selector

Keep the first r sites of the patch, counting from its western end.
For each target i, find the smallest r that ever triggers that
detector. A finite period bound makes this a terminating search,
although the general bound is very large.
[ResetThreshold](../../../Rule30/BobbinRelayRailTwentyThreeResetThreshold.lean)
proves that the answer lies between 1 and 1281 inclusive. Its value
can only increase or stay the same with distance.

[ResetSwitch](../../../Rule30/BobbinRelayRailTwentyThreeResetSwitch.lean)
checks the two choices r−1 and r. They differ at exactly one initial
site. With the shorter patch, the target and every tile farther west
stay quiet forever. With the longer one, the target and all tiles
before it have recurring arrivals.

A nondecreasing sequence of integers between 1 and 1281 changes at
most 1280 times. [Reset.uniform](../../../Rule30/BobbinRelayRailTwentyThreeResetUniform.lean)
therefore gives one fixed pair of rows for the entire infinite suffix.
For a fixed delay and data layout, the same selector either keeps that
suffix on its clock forever or reaches **every** tile. The argument
does not bound where the last change of selector occurs. The full
1281-site installation has no such dependence on the data.
