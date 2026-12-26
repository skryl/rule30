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
The next challenge is to use a computed result together with
another independently delivered operand on the same running gate.

## Reproduction

[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight_link.py)
regenerate the masks, the period witnesses, the literal launch and
the shorter example. At d=0 the packet begins beyond 1,234,935
sites of periodic stock. A direct AVX-512 replay on w=129 through
tick 1,097,744 gave the following bytes at turns n+1, n+2 and
n+3. The final site is −137218.

| u | v | n+1 | n+2 | n+3 with z=0 | n+3 with z=1 |
|---|---|---|---|---|---|
| 0 | 0 | 212 | 110 | 24 | 25 |
| 0 | 1 | 212 | 111 | 88 | 89 |
| 1 | 0 | 213 | 70 | 88 | 89 |
| 1 | 1 | 213 | 71 | 183 | 182 |

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkShortRun
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_link
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_link --deep --backend avx512
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_link --deep --backend avx2
```
