# Three adjacent Rule 110 cells regenerate every six ticks

[Run the three-cell strip](https://rule30.computer/#circuits?demo=growth&mode=strip110&t=12) · [Flip a generated cell](https://rule30.computer/#circuits?demo=growth&mode=strip110&word=001%2FA&t=18)


Start with three bits A,B,C. The elementary Rule 110 update on this
strip with zero boundaries gives

    R(0,A,B) = A OR B,    R(A,B,C),    R(B,C,0) = C.

One ordinary Rule 30 orbit regenerates the **whole eleven-site code**
after this update, repeatedly, with a common period-38 western field.
At tick 6k, read the three values directly at consecutive sites
8−4k, 9−4k, 10−4k. All three become the inputs for the next visit.
No copy of the original input is supplied after initialization.

The width is fixed at three. The middle bit can alternate indefinitely
and the other two eventually stabilize. There is no simulation here of
Rule 110 on arbitrary widths.

## Exact initial row

The 11 sites starting at zero contain the corresponding integer,
least significant bit first. The first eight sites are auxiliary bits
that depend on the triple. Neither of the first two updated digits is
already a single raw site of the initial code across the eight inputs.
All sites at or above 11 can be arbitrary.

| Input | Code | Next | New code |
| --- | ---: | --- | ---: |
| 000 | 80 | 000 | 80 |
| 001 | 1033 | 011 | 1776 |
| 010 | 622 | 110 | 942 |
| 011 | 1776 | 111 | 2032 |
| 100 | 282 | 100 | 282 |
| 101 | 1520 | 111 | 2032 |
| 110 | 942 | 110 | 942 |
| 111 | 2032 | 101 | 1520 |

Repeat the following bits from site −1 outwards to the west.

```text
00000100110100100100110000010001010000
```

At every visit the ten sites immediately west of the code contain 19
in increasing-site order, low bit first. After six ticks, the new
origin is four sites west of the old one. The first proof checks the
38 phases of the field and all four possible eastern extensions of
each packet in its six-tick light cone. It proves that the western
half-line is preserved independently of the packet.

## Interventions on the generated row

At **any** visit the whole 11-site packet can be replaced with any
other valid packet. Every subsequent visit follows the replacement
under the same western command. This diagnostic can change multiple
sites.

There are also two one-site tests. Starting from 001, the orbit reaches
011 and then 111. At 111, reversing the actual A site alone makes 011.
Reversing the adjacent B site alone makes 101. In each separate test,
the next middle output changes from 0 to 1. Every subsequent middle
output is opposite to the unedited trajectory, with matching A,C.
This applies on every visit to 111, even after many previous cycles.
The two toggles are tested separately. Arbitrarily flipping a data site
can invalidate the code.

A third test uses the first output. At 001, reversing only the A site
does not yet give the full code for 101. Six ticks later the entire
packet is the proper successor of 101, namely 111 instead of 011.

## Checks

[Three](../../../Rule30/DoubleRelayReelThree.lean) proves `returns`, `sweep`
and `Live.feedback`. [ThreeWrite](../../../Rule30/DoubleRelayReelThreeWrite.lean)
proves `Live.restart`, `Live.reversal`, `persists` and `initialHigh`.
The namespace is `Rule30.DoubleRelay.Reel.Three`.

```sh
lake build Rule30.DoubleRelayReelThreeWrite
python3 -m research double_relay_reel_three 001
python3 -m research double_relay_reel_three 001 --edit 2 --pin A
python3 -m research double_relay_reel_three 001 --edit 2 --pin B
python3 -m research double_relay_reel_three 001 --edit 2 --replace 110
python3 -m unittest discover -s tests -p test_double_relay_reel_three.py
```

The replay evolves the original Rule 30 cone through all visits. The
tests compare complete regenerated packets with an independent
cell-by-cell cone and exercise all 64 initial and replacement pairs.
