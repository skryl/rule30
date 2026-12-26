# A distant four-literal packet reaches a running AND gate

A single 27-site patch can be placed arbitrarily far west in the
periodic background for [WestEight command 8](TWIN_GATED_WEST_EIGHT_LOOP.md).
Four sites contain the literals u, v, NOT v and z. The other cells of
the patch are fixed. After the gate has run for a prescribed number
of turns on any finite eastern input, it receives u and v, then
computes **(u AND v) XOR z**. The same fixed western period applies
at every distance and on all assignments. Only ordinary Rule 30
acts after launch.

[Physical theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkShortRun.lean) ·
[Transport period](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkShortLoop.lean) ·
[Gate law](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLink.lean) ·
[Replay](bobbin_relay_rail_twin_gated_west_eight_link.py)

## Literal launch

Choose any nonnegative d and let n = 137216(d+1)−1. On sites
−1, −2, −3, … repeat this 67-cell word, starting with its first bit.

```text
1101010101101001010111000110111001101011001011101111010101111000010
```

Replace the 27 sites −9n−1 through −9n−27 in that order by this
integer, least significant bit first.

```text
0x25aa59 XOR (u << 8) XOR (v * 0x220000) XOR (z << 26)
```

From site zero eastward put any finite word w followed by zeros.
The three inputs vary independently of w.

| Site | Launch bit |
|---|---|
| −9n−9 | u |
| −9n−18 | v |
| −9n−22 | NOT v |
| −9n−27 | z |

At turn k, pin i is the cell at site i−k and tick 8k. Through turn n
the **entire eastern register** is exactly what k repetitions of
command 8 would produce on w. Each turn has grown the register by
nine positions. Then these readings hold.

| Turn | Pin 0 | Pin 3 |
|---|---|---|
| n+1 | u | |
| n+2 | v | NOT u |
| n+3 | (u AND v) XOR z | |

These are moving observations. There is no halt signal. Changing
d moves the packet and its arrival date. This western input route
is compatible with barriers to influence from the east.

## Why the same small patch works

1. On any register a sequence of commands 8, u, 2+v, 4+z gives
   the three observations above. Starting with all 256 possible
   contact bytes, allow seven arbitrary new high bits at every step.
   The first step leaves 53 possible bytes. The next leaves eleven.
   The third leaves eight when u=0 or six when u=1. Lean checks the
   transfer masks and the last operation on these sets. The last
   waiting command 8 supplies the first of the four steps.
2. To delay an arbitrary command list by n turns, prepend n copies
   of 8 in the [western compiler](TWIN_GATED_WEST_EIGHT_COMMAND.md).
   The [first 9n cells](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkStock.lean)
   are exactly the period above. Each following cell is updated by
   XOR with a function of 16 cells nearer the contact. Consequently
   doubling any return period for a prefix suffices for one more
   cell. This gives a [general bound](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkDelay.lean)
   of 67 times 2 to the block width. At one turn before this return,
   [three forward turns](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkShort.lean)
   from a known phase prove the four-literal formula.
3. For this particular block, a much shorter return suffices. The
   [kernel certificate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkShortCycle.lean)
   packs 32 pieces of the trajectory in parallel, each with all
   eight assignments. After 64 laps of 67 turns each piece has
   reached its successor. The last reaches the first. A
   [physical step lemma](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkShortStep.lean)
   proves this for the actual 27 cells. Chaining the pieces gives
   the spacing 32 × 64 × 67 = 137216. The whole row need never
   return. The extra western material of the original compiler
   lies outside the cone and can be replaced by the common stock.

## The computed NAND controls a third operand

A [29-site packet](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleBoard.lean)
uses the same western period. For this construction put
n = 137216(d+1)−2, one turn earlier. Following 9n cells of stock,
put these 29 bits in the same order from east to west.

```text
0x4d5df09 XOR (u * 0x5100) XOR (v << 17) XOR (e * 0x18000000)
```

At offsets 9, 13 and 15 the initial bit is NOT u. Offset 18
holds v. Offsets 28 and 29 both hold e. All other bits are fixed.
The [period check](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleLoop.lean)
carries the 29 cells to the [last four turns](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleData.lean).
Again every finite eastern word works.

Write p = −n−3 and t = 8(n+3). Commands u, 2+v and 5 follow the
n waiting commands. The contact now holds NAND(u,v).

| Tick | p−2 | p−1 | p |
|---|---|---|---|
| t | 1 | NOT e | NAND(u,v) |
| t+1 | | u AND v AND e | |

The [last step](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleRun.lean)
uses the NAND directly as its right input. Flipping e changes the
two westernmost sites of this packet. Its rightmost effect travels
at speed one from −9n−28. At t it is exactly at p−1, so every site
from p eastward still agrees between the two assignments of e.

## Continuing from the product

The 29-site construction can run a chosen list of commands after
this last step. A further [western preparation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTriplePrepare.lean)
changes only the sites strictly west of −9n−29, leaving the patch
and the eastern data exactly as above. Its contents can depend
jointly on the inputs and the desired commands. The resulting
**full** initial row therefore has a coupled encoding. Its far
west is period 65 with one fixed phase for all inputs, spacings
and scripts.

The first new contact is at p−1, tick t+1. It is the generated
three-input product. Choose command 6 to negate it or 7 to keep it.
[Both laws](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleSelect.lean)
hold for every choice of eastern data. On the all-high assignment,
the [gate table](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTriplePin.lean)
changes value if its low argument alone changes while its seven
other arguments are fixed. This sensitivity check involves no
edits to the physical run. Any [remaining commands](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleContinue.lean)
execute on the growing register. The ordinary WestEight controller
then runs forever on the same row.

## What can be repeated

For the original period-65 command encoder, the
[packet theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkRun.lean)
works at every occurrence in an arbitrary finite sequence, including
back-to-back packets. The original bound of 5+545m exceptional
western cells for m instructions still applies. This encoding can
mix different operands nonlinearly while constructing the initial
cells. The independent *command* choices do not establish an
initial literal projection for this sequence.

The period-67 construction above provides the literal projection
for one packet and the whole preceding wait. The proof ends at the
last read and its eastern cone. It gives no schedule for subsequent
operations. A [second alignment](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLinkSend.lean)
has a 72-site patch with more literals and a small n=2 example.
The three-operand extension leaves open how to deliver fresh
independent inputs repeatedly while keeping a literal projection
of the complete initial configuration.

## Reproduction

[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight_link.py)
regenerate the masks, the period witnesses, the literal launch and
the shorter example. At d=0 the packet begins beyond 1,234,935
sites of periodic stock. AVX-512 and AVX2 replays on w=129 through
tick 1,097,744 gave the following bytes at turns n+1, n+2 and
n+3. The final site is −137218.

| u | v | n+1 | n+2 | n+3 with z=0 | n+3 with z=1 |
|---|---|---|---|---|---|
| 0 | 0 | 212 | 110 | 24 | 25 |
| 0 | 1 | 212 | 111 | 88 | 89 |
| 1 | 0 | 213 | 70 | 88 | 89 |
| 1 | 1 | 213 | 71 | 183 | 182 |

Both engines also checked the eight 29-site launches at d=0
through tick 1,097,737. For the coupled continuation, the native
runner sampled the two required speed-one traces on this launch.
Reversing adjacent columns reconstructed exactly the additional
63 initial sites in the cone of seven subsequent commands. A
fresh replay from that prepared initial interval gave the same
contacts on both engines, beginning with the product.

| u,v,e | Commands | Contacts |
|---|---|---|
| 1,1,1 | 6346635 | 10101011 |
| 1,1,0 | 7346635 | 00101111 |

The finite replays omit the portion of the prepared west outside
the cone. Lean covers that portion and the infinite continuation.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTriplePin
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_link
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_link --deep --backend avx512
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_link --deep --backend avx2
```
