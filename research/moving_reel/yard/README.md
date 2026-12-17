# A returning register reads a line of literal contacts

Three neighboring Rule 30 cells at the origin launch a register,
reach a prescribed distance east, read one bit at each of a sequence
of distinct physical sites, and return the result to those same three
cells. One installation repeats the entire loop indefinitely. A second
uses the **same two periodic backgrounds for all data and lengths**,
completes one loop, then keeps the result traveling west forever.

The line can be arbitrarily long. It is programmed in advance.
The returning packet carries up to **four states** and its parity
mode stores **one bit** in three copies. The control sites are restored
from the prepared western field on each pass. Keeping an arbitrary
edit to those sites for the next pass remains open.

## The trip

Use the [stationary register](../station/README.md) at sites
0, 1 and 2, holding `C, !B, !A`. All eight input triples use the
same controller for a given program. Every site east of 2 is free.

Let `m` be the number of contacts including any leading controls.
Write `F = 13270 + 60m` and `P = 13270 + 70m`. The following offsets
are relative to the beginning of each trip.

| Tick | Site | Physical state |
|---:|---:|---|
| 14 | −6 | Rule 110 answer of the three starting inputs |
| 156 | −79 | Selected four-state map evaluated |
| 216 | −109 | Launch toward a receiver 112 + 6m sites east |
| F | 6m | Three literal cells ready to return |
| F + 10i | 6(m−i) | Contact i immediately west of the three cells |
| P | 0 | All three new cells at their original sites |

The [port](../../../Rule30/MovingReelPort.lean) consumes a 16-cell word.
The low-bit-first integers 65276 and 32508 differ **only at the
last site**, immediately next to the data. The first transports
every recurrent register intact. The second tests its lowest bit.
Both move the three cells west six positions in ten ticks. Their
entire western continuation is identical, even if that one command
cell is changed just before execution.

| Physical input, low bit first | 65276, contact 0 | 32508, contact 1 |
|---|---|---|
| 000 | 000 | 111 |
| 001 | 001 | 111 |
| 011 | 011 | 111 |
| 111 | 111 | 000 |

For each input, all four bits of the remaining eastern light cone
are free. [Rail](../../../Rule30/MovingReelRail.lean) composes any finite list
of contacts. [Arch](../../../Rule30/MovingReelArch.lean) proves the full trip
and [Yard](../../../Rule30/MovingReelYard.lean) proves all visits with an
eventually periodic western field. This field may depend on the map
and the line of contacts.

## A checksum and a precise sensor

Use table `3113`, then contacts `11` followed by any binary word w.
Here `m = 2 + length(w)`. The first two contacts initialize the
checksum to zero. For each split `w = q ++ [b] ++ r`, the site
`6(1 + length(r)) − 1` holds `!b` immediately before the read.
The next three sites **each** hold the parity of q. Contact 1
toggles all three, while contact 0 leaves them unchanged. Every
return writes the parity of w to all three original sites.
[Parity](../../../Rule30/MovingReelParity.lean) and
[Payload](../../../Rule30/MovingReelPayload.lean) prove this for every pass.

For a fixed installation compare site −948 at ticks t and t + P
for **every** t. The receiver never needs to know the current phase.
For `A = 0` the two readings differ exactly when

* t = 1,589, and
* the actual Rule 110 answer at tick 14 differs from the parity of w.

The second sample arrives one full trip after the first. The delay P
depends on the installed length. The equivalent spatial test uses a
finite cone of radius P. [ArchTrace](../../../Rule30/MovingReelArchTrace.lean)
shows that every other sample within a trip is independent of the
register, including the gaps between launches and landings.
[Difference](../../../Rule30/MovingReelDifference.lean) gives the more general
criterion for arbitrary maps and arbitrary initial triples.

In a **diagnostic** run only, reverse the one command cell for any
payload contact during any trip k, counting from zero. That return
writes the opposite checksum. The following trip restores the correct
checksum, as do all later trips. Across the entire column at −948,
the diagnostic run differs from the ordinary run at exactly one tick,
`P(k+1) + 1589`. See [RailReset](../../../Rule30/MovingReelRailReset.lean)
and [RailPulse](../../../Rule30/MovingReelRailPulse.lean).

## Fixed backgrounds with an infinite continuation

[RailRange](../../../Rule30/MovingReelRailRange.lean) loads one arbitrary
checksum trip between the period-14 field `field 8` west of the patch
and a blank east. The west agrees with this field for every site
`i ≤ −32 − 17P`. All data lengths use that same phase. After returning
to site 0, the register continues on the
[permanent stream](../../../Rule30/MovingReelRailTail.lean) of contact 1.
At every tick `P + 10k`, the site `−6k−1` is low and all three cells
starting at `−6k` hold the checksum XOR the parity of k. This is an
infinite sequence of fresh physical contacts with a constant
instruction. It does not supply new independent memory bits.

## Reproduce

```sh
lake build Rule30.MovingReelRailRange
make orbit_fast preload_fast
python3 -m research moving_reel_yard 11100101100 --turns 4
python3 -m research moving_reel_yard 11100101100 --turns 4 --flip 1 7
python3 -m research moving_reel_yard 11010111001 --stream 10000
python3 -m unittest discover -s tests -p 'test_moving_reel_yard.py'
```

The [native replay](moving_reel_yard.py) accepts the full contact list
for repeated trips. Stream mode takes the payload alone and prepends
`11`. In repeated mode it builds the requested turns plus one for the
light cone, checks every contact, and compares all overlapping sensor
samples. An AVX-512 run with 515 contacts reached site 3,090 and
returned every 49,320 ticks. A separate fixed-background run checked
10,000 consecutive toggles through site −59,994. The infinite claims
are Lean theorems.
