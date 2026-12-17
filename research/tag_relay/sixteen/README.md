# Sixteen Holly Four values on one eastbound lane

One fixed 175-site input format sends **all sixteen** values of the
[Holly Four](../../hidden_tile/holly_four/README.md) packet to different arrival
times on the period-101 eastbound lane. No value is reserved or merged.
The 16 runs have the same exterior, patch and padding. They differ
only at the original packet sites 0 through 29.

## Read the result

Choose any distance parameter n ≥ 98. In order of k from 0 through
19, inspect the single Rule 30 cell

```text
tick = 974 + 10n + 9k
site = n − 159 + 11k
```

The first low occurs at the k listed below. Every earlier reading is
high. Readings after that low can vary. The four displayed bits come
from the actual row at tick 1, sites 1, 7, 19 and 26.

| Packet phase | Four bits | First low k |
| ---: | :---: | ---: |
| 0 | 0110 | 7 |
| 1 | 1001 | 15 |
| 2 | 0001 | 19 |
| 3 | 1110 | 17 |
| 4 | 0100 | 5 |
| 5 | 1010 | 8 |
| 6 | 0000 | 14 |
| 7 | 1101 | 10 |
| 8 | 0111 | 1 |
| 9 | 1000 | 3 |
| 10 | 0010 | 18 |
| 11 | 1100 | 16 |
| 12 | 0101 | 6 |
| 13 | 1011 | 0 |
| 14 | 0011 | 13 |
| 15 | 1111 | 11 |

## Launch and receiver interface

The finite patch consists of the following three words, low bit at
the western end.

* Sites −64 through −1 hold `0x3328ace3678b2e86`.
* Sites 0 through 29 hold the Holly Four shell, padded with a zero
  if its normal width is 29.
* Sites 30 through 110 hold `0x106028913caf6e5e7cc87`.

Fill the west with stock phase 47 in the Lean convention and the east
with zeroes. For a fixed n, only sites −1135−9n through 816 are needed.
Both sides outside this interval may be completely arbitrary. The
interface therefore leaves the western tape free for a receiver.

At tick 974+10n start a moving frame at site n−159. Until the selected
delay of 9k ticks, the first two cells of this frame are the common
stock pair. At delivery the first 2k+2 cells agree with that stock
except for the low at position 2k. The result is stronger than just
an array of observed first lows.

The transmitter requires the common eastern padding. Applying it after
a prior operation which guarantees only the 29- or 30-site H4 packet
would require restoring that padding too. This result delivers a
moving signal. It leaves the design of a receiver that recovers all
sixteen values at the launch site open.

## Verification

* [Transit](../../../Rule30/TagRelayTransit.lean) lifts a finite set of lane
  entries to an arbitrary-distance common receiver interface.
* [Sixteen](../../../Rule30/TagRelaySixteen.lean) checks the raw launch cones,
  stock alignment and entry times.
* [Pass](../../../Rule30/TagRelaySixteenPass.lean) proves the physical encoding,
  separation, readout and exact first-low law for every distance.
* [Replay](tag_relay_sixteen.py) checks raw orbits independently of
  the Lean cone certificates. Tests include all 16 inputs at minimum
  distance, changed exteriors and long-range reception.

```sh
lake build Rule30.TagRelaySixteenPass
make orbit_fast
python -m research tag_relay_sixteen --distance 5752
python -m unittest discover -s tests -p test_tag_relay_sixteen.py
```
