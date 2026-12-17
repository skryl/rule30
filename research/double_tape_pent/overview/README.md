# A stationary five-state controller

`Rule30.DoubleTapePent` preserves all five packet labels between visits
to the same physical sites. One common lower tape accepts every
starting state. A payload of D turns takes **5836 + 73D ticks**,
including release and return, and consumes the same number of lower
tape cells. All 3125 transformations take **6566 ticks** each via
`table`. A single live pin can instead select either generator of
the symmetric group on five letters every **6201 ticks**.

The names below are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent`.

## Where the five states live

Read the first qualifying row of the table. Each condition assumes
the certified `Mode` at a loop boundary. Packed words begin at site
−2 with their least significant bit. Packet labels are indices into
the five eight-bit words 78, 238, 26, 50 and 178.

| State | Condition | Width | Packed word | Released packet | Packet to return to this state |
|---:|---|---:|---:|---:|---:|
| 0 | −2 low | 2 | 2 | 0 | 2 |
| 1 | 7 low | 12 | 3415 | 1 | 3 |
| 2 | 18 high | 22 | 1394519 | 2 | 4 |
| 3 | 27 low | 31 | 1436895063 | 4 | 1 |
| 4 | otherwise | 41 | 1455820195671 | 3 | 0 |

The opening proof also tracks every intermediate return of the
eastbound marker. In phase q, for i from 1 through q, a reading
at tick t = 10i − q starts at site −2 + t and has width 11q − 9i + 2.
The proof combines these readings with one- and three-tick propagation
during the first three release commands. This gives enough information
to keep all five cases distinct even with unknown data on the right.

`Mode.select` starts from phase 4 and switches to phase 0, 1, 2 or 3
by toggling the respective sets {−2}, {7, 9}, {18, 19} or {27, 31}.
`single` certifies the change from 4 to 0 at one cell.

## Crossing and return

`Loop.send` measures the released packet after 41 commands at tick
533 and site −248. The answer starts at site −248 − 6D after
533 + 13D ticks. Another 35 commands expand the five packets to
certified lengths 64, 53, 58, 54 and 53 in destination order.
A seven-bit guard with packed value 110 joins the packets to the
period-101 stock.

`Impact.lane` checks the first surviving marker in each case,
respectively 158, 107, 56, 65 and 74 ticks after expansion.
The rest of each path consists of ten-tick legs, each advancing
one physical site. For d = 404 + 6D the return from the expanded
packet takes 808 + 10d ticks. The border proof uses the same lower
preimage in all five cases. Thus a fresh payload can immediately
consume the live answer.

* `Stream.execute` and `Stream.read` run arbitrary infinite sequences
  of devices with variable costs. Every requested initial lower site
  uses only a finite program prefix.
* `Stream.Patch.correct` permits arbitrary exteriors for T ticks
  of complete loops. The lower program occupies −2 − T through −3
  and the 82-site header occupies −2 through 79.
* `Stream.Repeats.run` constructs an effective encoding for an
  ultimately periodic sequence of payloads. If the prefix and one
  cycle take T ticks, the patch and western period together use at
  most 46 + T + 2^(2T) cells. The eastern exterior is blank.

## A stationary command pin

`literal b` uses five copies of 140453 with bit 18 of the first
command set to b. Relabel station states by swapping 3 and 4.
`literal_next` then implements addition of 3 modulo 5 on a low pin
and the transposition of 2 and 4 on a high pin. These are the
generators used by the existing five-state Barrington compiler.

`Word.prefix_state` reads the state after every prefix at the same
four sites. `Word.command` reads the current bit at site −249 after
533 ticks of that loop. `switched` proves that inverting just this
site selects the other operation and preserves the full unread
lower tape. These instructions retain finite control. Unbounded
counter storage still requires a separate reusable data path.

## Replay

```python
from research.double_tape_pent.overview.double_tape_pent import literal, replay, table

p = [literal(0), table((2, 0, 0, 3, 1))]
assert [r.after for r in replay(p, 0)] == [4, 1]
assert [r.after for r in replay(p, 0, flip=(533, -249))] == [0, 2]
```

`double_tape_pent.py` samples both packets, the opening and all
applicable intermediate readings on a single orbit. Use certified
devices with `Loop`. The raw Python constructor checks command width.

```sh
lake build Rule30.DoubleTapePent
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_tape_pent.py -v
```
