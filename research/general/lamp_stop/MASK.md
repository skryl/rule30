# One physical input command per selected Track bit

For a compact controller-level test of two consecutive turns, see
[the two-strip bank](BANK.md).

Choose a binary substitution payload P, a fixed set of nonnegative addresses K,
and a polarity. For any finite selected word w, a single ordinary Rule 30
run gives both the complete Track substitution display and a stationary
alarm. With positive polarity the alarm fires iff some address in K is
high in w. With negative polarity it fires iff none is high. Missing
addresses do not count. The mask may be an arbitrary function of the index.

The alarm needs no tape decoder. Watch sites −6 through 1 for the same
eight-cell word on every tick. For m = 2|P| + 6|w| + 4, every firing run
has its first match at 216m + 21 and further matches exactly every 17 ticks.
The other runs avoid the word forever. The [main theorem](../../../Rule30/LampStopMaskStream.lean)
places the display, exact train and eventual alarm on the same orbit.
[Mask.common](../../../Rule30/LampStopMask.lean) proves that changing the
input, mask or polarity at fixed width leaves the entire western receiver
unchanged.

## What the data packet does

Write A for swap01, B for swap12 and M for merge. A data low is one B.
A data high is one M. The following five commands are fixed by the address
alone. The trit holds 0 if there have been no hits yet, otherwise 1.

| Incoming trit | Selected bit | After B or M | Unmasked classifier ABMAB | Masked classifier AMABA |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | 0 |
| 0 | 1 | 1 | 0 | 1 |
| 1 | 0 | 2 | 1 | 1 |
| 1 | 1 | 2 | 1 | 1 |

The initial 2|P| A packets reserve time for viewing the data. The last
four are AAAA for positive or AMAB for negative polarity. Only one command
per letter depends on its value, independently of the size of P. That
command is a 326-cell packet. B and M differ at 36 initial sites.

## A raw substitution mark changes the whole future train

In the data packet for index i, observe the physical cell at

```text
t = 432|P| + 1296i + 137
j = 1 + 110(6(|w| − i) + 4) − 55
```

Its value is exactly w[i]. A complementary site at j + 6 carries the
single-zero alternative. If P is nonempty, j is the high lane of the slot
for P[0]. The symbols P[1:] have their own slots at earlier times during
the common idle pairs. These are reads of the same unconsumed data packet.
An observer collects the slots in logical order, deletes all-zero slots,
and reads X0 = 10000000 and X1 = 01000000. This gives the substitution
0 ↦ 0, 1 ↦ P, with the phase read at a fixed terminal trit position.
The observer uses P and the input length. It makes no data-dependent
choice of sites. The complete slot order spans multiple rows.

On a separate comparison path, toggle only (t,j). Just 79 ticks later,
the trit has exactly the value for the opposite command. Its full unread
neighbor has survived. Every farther western packet is intact by the
light-cone bound. [Mask.rejoin](../../../Rule30/LampStopMaskGate.lean)
proves restoration of the whole command invariant.
[Mask.compared and Mask.critical](../../../Rule30/LampStopMaskPulse.lean)
give the train on **every tick**. It agrees with the one for w with
bit i toggled. For K = {i} this reverses the verdict for every input.
The comparison leaves earlier tail samples in the past. It tests the
physical wire into the detector, without claiming an altered substitution
tape. No intervention occurs on the actual run.

## Packed replay

```sh
python -m research.general.lamp_stop.mask 01 101 1 --edit 1
python -m research.general.lamp_stop.mask 1100 01001 1 --edit 1
python -m research.general.lamp_stop.mask 0101 011 1 2 --edit 1
python -m unittest discover -s tests/python/general -p test_lamp_stop_mask.py
```

| P | w | K | Ordinary hits through three periods | Toggle lead 1 |
| --- | --- | --- | --- | --- |
| 01 | 101 | {1} | None | 5637, 5654, 5671 |
| 1100 | 01001 | {1} | 9093, 9110, 9127 | None |
| 0101 | 011 | {1,2} | 6501, 6518, 6535 | 6501, 6518, 6535 |

This is a one-pass receiver for a supplied selected word. Its standalone
test is regular. To use it in a universal simulation, a repeated physical
producer would have to supply the next selected words on the same orbit.
A theorem about a fixed address in each separate fresh input does not
supply that feedback. See [Plate](PLATE.md) for a second physical display
that also incorporates the scanning phase.
