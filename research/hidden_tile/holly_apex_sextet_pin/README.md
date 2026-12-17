# One live cell controls every later alarm

The [six-input classifier](../holly_apex_sextet/README.md) writes
the Bobbin exhaustion bit at **site +245, tick 1,282**. Under ordinary
Rule 30, the value of this cell controls every later copy of the
stationary alarm. A separate one-cell intervention establishes that
the receiver actually uses the bit.

## Ordinary run

Choose six independent X/Y inputs with one trailing zero. From
tick zero onward Rule 30 alone determines every cell. At tick 1,282
a receiver occupies the following sites.

| Sites | Contents |
| --- | --- |
| Below +44 | Common western continuation |
| +44 through +234 | Common 191-cell receiver prefix |
| +235 through +244 | Ten context cells |
| +245 | One live decision bit |
| Above +245 | Arbitrary for the receiver |

All 64 inputs reach this layout. The 23 exhausting cases put a
one at +245. The 41 nonempty cases put a zero there. Six of those
41 have the same context as the exhausting cases. The context alone
cannot tell them apart.

At tick 1,408 the receiver produces a moving shell at +170. Lift
brings it to the stationary register at tick 1,851. Site −884
repeats the decision at ticks `3966 + 20569k` for every nonnegative
`k`. The 17-sample [unclocked alarm](../holly_apex_sextet/README.md)
has its first window at tick 3,960 on all and only high inputs.

## A causal test

Take the tick-1,282 row and flip just site +245. Evolve that altered
row by Rule 30. **All 23 positive cases go silent and all 41 negative
cases ring.** The flip reverses every future copy. There are no extra
matches between copies, even in the first 569 ticks after the change.

This second experiment deliberately edits a cell. The unaltered
machine generates its own bit and transmits it without any such edit.
The earlier observation at +472, tick 679 establishes agreement with
the answer. The stronger causal statement here concerns +245 only.

## Receiver interface

A separate source can use the same receiver if it produces the
required western continuation, the common prefix, and one of the
three context words 386, 493 or 506 in low-bit-first order. Both
decision values work with each of the three contexts, regardless
of the entire eastern half-line. The six-record circuit naturally
produces contexts 493 and 506. The receiver also accepts 386.

This is a one-time handoff to an indefinitely repeating alarm.
The six-record classifier has fixed input size and fixed timing.
Producing a compatible handoff from an unbounded live queue at
arbitrarily late times remains open.

## Verification

* [Socket certificates](../../../Rule30/HiddenTileHollyApexSextetPinCode.lean)
  cover all six context and bit combinations plus all 64 naturally
  arriving packets.
* [Physical control](../../../Rule30/HiddenTileHollyApexSextetPin.lean)
  proves that the exact existing orbit arrives with the proper
  western continuation. Changing the one site leaves the other
  receiver assumptions intact.
* [Alarm proof](../../../Rule30/HiddenTileHollyApexSextetPinAlarm.lean)
  separates `autonomous` from `intervention` and `toggle`.
* [Replay](hidden_tile_holly_apex_sextet_pin.py) runs the receiver
  on its own and checks the original and toggled trajectories.

```sh
lake build Rule30.HiddenTileHollyApexSextetPinAlarm
make preload_fast orbit_fast
APEX_SEXTET_PIN_FULL=1 python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_sextet_pin.py'
```
