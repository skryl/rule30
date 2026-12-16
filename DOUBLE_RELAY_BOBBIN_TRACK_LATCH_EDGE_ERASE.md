# Why two intact high pulses matter

On the [marked Script compiler](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_EDGE.md),
every nonhalting input emits high Walker samples at **all seven
residues modulo seven**, arbitrarily late. A single absolute residue
cannot certify a halt. Two consecutive high pulses suffice with the
[Duo](DOUBLE_RELAY_BOBBIN_TRACK_LATCH_DUO.md) tests, but even one
missing high can give a false positive.

## A recurring sequence of 1,461 highs

Each macro step reproduces a leading panel with 1,461 zero bits.
The first high of each such bit is at offset 16 of a 24-command
record. [Edge.Script.initial_window and late_window](Rule30/DoubleRelayBobbinTrackLatchEdgeReturn.lean)
certify the following sequence for the first panel of **every** input
and arbitrarily late panels on every nonhalting input. Here j ranges
from 0 to 1,460 and d is the common transport delay.

| Observation | Exact value |
| --- | --- |
| Padded command offset | 16 + 24j |
| Prepared arrival mod 7 | (d + 1 + 6j) mod 7 |
| Literal arrival mod 7 | (d + 4 + 5j) mod 7 |

The highs are consecutive. [Window.Run.cover](Rule30/DoubleRelayBobbinTrackLatchEdgeWindow.lean)
proves that every seven-high window within the panel visits all
seven phases. In particular, starts j = 0 through 1,454 all work.

## One deletion

Before adding d, the initial three phases on a prepared panel are
**1, 0, 6**. On the literal panel they are **4, 2, 0**. Delete only
the middle high and both the gap test and the fixed-phase test pass.
[Edge.Script.erase and false_pair](Rule30/DoubleRelayBobbinTrackLatchEdgeErase.lean)
exhibit this on every nonhalting Script run after any given bound.
The other two highs are genuine source events and no other pulse is
inserted, suppressed or retimed.

## Arbitrary deletions

`Edge.Script.imitate` proves that for **any** prescribed infinite
sequence of residues, the nonhalting input supplies a strictly
increasing sequence of genuine high dates with exactly those residues.
Each date may be required to exceed a prescribed lower bound. Such a
subsequence can imitate the phase stream of a halting input by
suppressing all intermediate pulses. This rules out even an unbounded
reader given only arrival residues and arbitrary omissions. It says
nothing about readers receiving full timestamps or tighter loss
guarantees.

```sh
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_edge_erase.py'
```

The tests check the leading bits of nine successive packed Script
panels. A separate small exact clock replay on payload 001 and input
00000000001 checks the false pair at each common delay modulo seven.
