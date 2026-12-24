# Reading every instruction at the moving collision

One probe reads both the stop flag and the entire next instruction at
a moving physical front. It needs no separate command station, initial
instruction or phase alignment. Even the first instruction arrives
through the same kind of collision.

A complete instruction takes **54 adjacent pairs** at a fixed spacing.
Each pair consists of two simultaneous raw Rule 30 cells. The near cell
is one place east of the far cell. In near, far order

| Pair | Seeking the first split | Reading the 53 remaining bits |
| --- | --- | --- |
| 11 | Continue at the same stride | Cannot occur |
| 01 | Halt immediately | One |
| 10 | Begin the instruction | Zero |

The reader still uses **one external straight line** to end each
return. Its distance from that line is unbounded. Selecting which
collisions count as visits still requires this observer. In particular,
01 elsewhere in the diagram has no unconditional meaning. This
construction does not establish intrinsic Rule 30 universality.

## A bit that chooses between halting and an infinite loop

Use a four-label program that decrements X twice. Either zero exit
halts. After the second successful decrement the program increments
Y forever. Start with X and Y positive. All these inputs use identical
western stock and the same first instruction. The second instruction
is different because the updated X may now be zero.

| Initial X | First card | Second card | First four bits of the second word | Outcome |
| --- | --- | --- | --- | --- |
| 1 | 66938415 | 207420690 | 0010 | Halt |
| 2 or more | 66938415 | 67491390 | 0011 | Continue forever |

On the second selected collision the fourth near cell is high exactly
when this program halts. The sample dates vary with the input. The
comparison covers all positive X and Y. It uses the same bit reader
as the general construction.

## The physical word

Each bit occupies one [Trigger](TWIN_GATED_BUNDLE_CHAIN_ESCORT_TRIGGER.md)
frame with G = 3. Its first two records are the complementary presets
from the [guard collision](TWIN_GATED_BUNDLE_CHAIN_ESCORT_GUARD_RUN.md).
At the threshold the guard splits in the specified direction. At every
earlier tested surplus it still reads 11. Shifting one frame and
spending its 14 units of gain restores the physical interface at
the same surplus. Thus the guard can be read again one frame later
without moving off the threshold.

A live card is 15 (1 + r + d (a + 64 d b)), where the instruction
maps r + d q to b + a q. A terminal card is zero. The first frame
contains one if the card is zero. The next 53 frames contain the
card, low bit first. The 719-label interpreter has d = 4314 and a
shared western period of 126576176688 cells. Its positions from
407 westward are independent of the input. The eastern tail is zero.

## Which collisions the reader visits

Use (tick, ray) coordinates, with physical site 408 + tick − ray.
Set C = 54 d, B = C + 54, L = B + C. Write

```text
W(R, t) = (370290 R + 15 t, 543348 R)
gate    = (31665, 46413)
```

Load C i front units for positive input i. The reader starts at
`gate` with stride W(54, C). After i strides the first split gives
the stop flag for i. Every selected contact for argument j is at

```text
W(B j − C i, C i) + gate.
```

At a live contact the reader takes 53 more steps of W(1, 0). It
returns to the line of W(1, −1), taking the first hop to the point
W(C, −L) relative to the start of the contact frame. Further hops
use that same W(C, −L) stride. The unique line crossing is after
j total hops, at frame L j − C i. This restores a front of L j units.

The last word selects a direction. For successive k starting at zero,
take t = r + d k and z = b + a k. From the line crossing the reader
samples at

```text
W(B z − L t, L t) + gate.
```

These points have constant spacing for each fixed command.
The earlier samples have surplus L (j − t) and read 11. At t = j
the first split gives the flag of the successor z and the procedure
repeats. All hops and strides stay inside the light cone.

## Verification

In the Lean namespace `Escort.Flash`, see `pair`, `word`, `first`,
`returns`, `restored`, `contact`, `read`, `outside` and `detector`.
The last theorem equates the reader's stop event with termination
of the supplied CM2 program. The four-label example is covered by
`stops` and `alternate`.

The independent native test runs one small periodic bank containing
the first four bits of each second word above. It samples five pairs
per frame on one Rule 30 orbit. These are compressed test inputs
for the local physical operation. The arithmetic checks of complete
reader paths instead supply synthetic pairs. Neither test evolves
the full interpreter.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashExampleStop
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_flash.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_flash
```
