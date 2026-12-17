# One local gate bit on visits at variable addresses

Site **17** senses two independent operands on every reached visit.
The entire half-line below 17 is identical at those visits.
Each test with both operands high lets the following tests proceed.
The first failed AND sends the stationary alarm. All four input
combinations are legal at each slot.

## Wiring

Start from the ordinary Flare row with bit `bit(38+j)` at site j.
At any increasing sequence of nonnegative addresses k, place a pair.

| Physical location | Bit or event |
| --- | --- |
| 21 + 143k at tick 0 | NOT a |
| 22 + 143k at tick 0 | b |
| Site 17 at tick 11 + 286k | NAND(a,b) |
| Site 2 at tick 39 + 286k | First missing high if NAND is high |

No initial cell depends on both operands. A skipped slot is the
unchanged pair 01, encoding two high operands. Choosing k = 2ⁿ
yields gaps 286 · 2ⁿ. The gaps can grow without a bound.
The gap schedule need not be known to either detector.

One reader watches **only site 17 every 11 ticks** from tick zero.
Its first high occurs exactly on the failed visit. The second reader
watches only site 2 on every tick. Its first 00 ends 28 ticks later.
If every AND succeeds both readers remain silent forever. On any
reached visit, set site 17 high and a flight is due at the precise
deadline. Set it low and that deadline is suppressed, whatever the
continuation above 17. This one-cell intervention is a separate
experiment on the generated bit.

The spacing belongs to the input. In particular, an idle run has the
same lower clock on the intervening waits and on the selected slots.
The labels of uneventful visits are external. A high ends the
stop-on-first-failure experiment.

## Two additional positive ANDs on the same orbit

For a finite array below m, replace the east from A = 227 + 143m
with the [Twin](../latch_duo_twin/README.md) header
and a blank tail. When all earlier tests permit continuation, the
same local gate reads the first positive AND at 440 + 286m. If that
is low, it reads a second independent AND at 462 + 286m. Each of
these highs also causes the first site-2 break 28 ticks later.
The word below 17 is identical for every reached visit of both kinds.
There is no intervention or reload between contacts.

The finite boards use one common period-143 west and a blank east.
They are silent forever exactly when every prior pair is high-high
and both terminal ANDs are low. Pure sparse lines with finite input
use the same period-143 background in both directions.

## Proofs and checks

The proofs combine the [Crest relay](../../compass_bell/crest_relay/README.md)
cell timing, the [Flare port](../../compass_queue/flare_port/README.md) veto
exclusion, and the two later wave decisions. In
`Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer`,
`Prepared.west`, `Prepared.control`, `Increasing.reached`,
`Increasing.offers` and `Increasing.station` cover the variable
spacing and one-site alarm. `complete` and `safe` cover the
terminal header. The tests run all 64 operand combinations for
three independent products, arbitrary blank gaps, and one-cell
interventions at the receiving site.

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoOffer
python3 -m research double_relay_bobbin_track_latch_duo_offer
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_duo_offer.py'
```

For addresses 1, 2, 4, 8 followed by m = 9, the four gate dates
are 297, 583, 1155, 2299. The two possible terminal dates are
3014 and 3036, with first breaks 3042 and 3064 respectively.
