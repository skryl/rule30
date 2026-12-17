# Four stationary states through a five-state device

`Rule30.DoubleTapeQuad` implements a stationary controller on a
Rule 30 row. Every payload may use an arbitrary five-state device
and an independent table mapping its five outputs to four station
states. One lower tape serves every starting state and every return.
If the payload takes D turns of 13 ticks, the complete operation takes
**3330 + 73D ticks** and consumes the same number of tape cells.

With an empty payload all 256 maps on four states take 3330 ticks
each. Consecutive payloads can have different lengths with no padding
or fixed upper bound. In particular the two bits of control may
represent four mutually exclusive combinations of live borrow flags.

## Physical observations

Names are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad`. A low cell at −2
denotes state 0. Otherwise a low cell at 7 denotes 1. Given two high
cells, a high cell at 18 denotes 2 and a low cell there denotes 3.
This readout assumes the full `Mode` invariant.

| State | Width from −2 | Packed prefix | Delayed reading | Released packet | Return packet |
|---|---:|---:|---:|---:|---:|
| 0 | 2 | 2 | 2 | 3 | 0 |
| 1 | 12 | 3415 | 8 | 2 | 4 |
| 2 | 22 | 1394519 | 35 | 0 | 2 |
| 3 | 31 | 1436895063 | 141 | 1 | 1 |

The delayed reading for phase q starts at site −2 + 9q at tick 9q
and has width 2 + 2q. The low bit is at the left of a packed word.
A common upper header initializes the four phases by changing
a subset of sites −2, 7, 9, 18, 19. States 0 and 3 differ only at −2.

The 15-command `release` produces the entering eight-cell packet
at site −92 after 195 ticks. The answer is at site −92 − 6D after
195 + 13D ticks. Both readings and the final stationary phase are in
`Loop.send`. `Loop.released` makes the complete payload interface
available for internal measurements and interventions.

## Why the station returns

A ten-command decoder chooses one of the four return packets. Next,
19 common commands expand the packets to distinct certified prefixes
of 37 to 42 cells. They meet the period-101 stock at relative position
−71. The collision uses only this stock below the expanded packet.
It produces a surviving eastbound marker in all four cases.

| Destination | Expanded prefix | Width | First certified lane after collision |
|---|---:|---:|---:|
| 0 | 341011363018 | 41 | 88 ticks |
| 1 | 428881224906 | 42 | 37 ticks |
| 2 | 11116881098 | 37 | 36 ticks |
| 3 | 230849914058 | 41 | 35 ticks |

`Impact.lane` verifies the collisions via checked one- and three-tick
steps. Let d = 195 + 6D be the shift to compensate. After expansion
the landing takes 808 + 10d ticks and uses 808 + 9d cells in the
right-moving frame. Each additional ten-tick leg advances exactly one
physical site. Since the stock phase index is site + 11 × time in
that frame, the phase shift of a leg is 110 − 9 = 101. This yields
the exact compensation at every payload length. `Arrival.border`
verifies the common cut, including the last thirteen ticks when the
second border bit may be concealed by its neighbor. The first bit and
the OR of the two suffice for the shared lower preimage.

## Infinite programs and finite patches

* `Stream.execute` and `Stream.read` cover the complete sequence of
  physical returns. `Stream.tape` computes each initial lower site
  from a finite prefix with at most one loop per 3330 sites, rounded up.
* `Stream.Patch.correct` allows arbitrary tails. For total time T,
  sites −2 − T through −3 carry the program and −2 through 59 carry
  the common 62-cell header with the selected initial state.
* `Stream.Repeats.run` gives a computable finite encoding for an
  ultimately periodic program. For T ticks through the prefix and
  first cycle, patch size plus western period is at most
  35 + T + 2^(2T). The common right exterior is blank. Only the
  program needs to repeat. The packet trajectory is computed live.

This controller retains a state on each return. It does not provide
repeated reads of arbitrary previously written counter magnitudes.

## Replay

```python
from research.double_tape.quad.double_tape_quad import Loop, replay, table

p = [table((1, 2, 3, 0)), Loop((140453,), (3, 2, 1, 0, 1))]
assert [r.after for r in replay(p, 0)] == [1, 0]
```

`double_tape_quad.py` builds a finite tape by inverting one stock
window and one dense command window per loop. It samples the packet
and phase locations on a single forward orbit. Use command words
from a certified five-state device. The Python constructor checks
width and table shape only.

```sh
lake build Rule30.DoubleTapeQuad
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_quad.py -v
```
