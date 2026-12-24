# Ten commands on an unbounded eastern word

A finite western patch selects any finite instruction sequence.
The eastern data can be chosen independently, even after the
whole program is encoded. Each instruction takes eight Rule 30
ticks. The contact moves one cell west and becomes an input to
the next instruction. When the instructions run out, the same
orbit continues [ordinary WestEight feedback](TWIN_GATED_WEST_EIGHT.md)
indefinitely. An [alternative controller](TWIN_GATED_WEST_EIGHT_LOOP.md)
runs a chosen cycle of commands forever. A [distant half adder](TWIN_GATED_WEST_EIGHT_COMMAND_RETURN.md)
shows how an old command bit can enter a later physical gate.

[Single command](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandPin.lean) ·
[Whole program](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandProgram.lean) ·
[Permanent information](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandRetain.lean) ·
[Independent replay](bobbin_relay_rail_twin_gated_west_eight_command.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight_command.py)

## Instruction set

Let W be the nonnegative integer packing the entire finite eastern
word, with bit zero at the contact. An instruction selects a mode
m and a single polarity bit u. At the corresponding turn the nine
actual cells from contact−9 through contact−1 pack 2m+u with the
westernmost bit least significant.

```text
H(x) = x XOR ((x >> 1) OR (x >> 2))
W'   = H applied eight times to (512 W + 2m + u)
```

H preserves a highest one. The new word gains exactly nine bits
per turn, counting zero as an empty word. The next contact is
a gate of W's low eight bits. Each pair of instructions has
complementary truth tables. **Only the low output bit changes**
if u changes at fixed W and m. Every site to its east agrees.

| Instructions in the replay | Mode m | Number of high outputs among 256 for u=0, u=1 |
|---|---:|---:|
| 0, 1 | 170 | 0, 256 |
| 2, 3 | 171 | 12, 244 |
| 4, 5 | 172 | 52, 204 |
| 6, 7 | 184 | 197, 59 |
| 8, 9 | 213 | 28, 228 |

Commands 0 and 1 write constants. Commands 6 and 7 have
algebraic degree eight since both weights are odd.
The [kernel checks](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandCharts.lean)
cover all 2,560 gate assignments.

## Loading a western program

Work back from the desired next western profile. Its nearest
eight cells encode the next mode or the release into ordinary
WestEight. For each of the 60 combinations of command and next
state there is a seventeen-cell header. Its nine nearest cells
are the instruction. Its other eight restore the next mode for
all 128 relevant eastern contexts. The rest of the desired
profile can be obtained by [inverting one bit at a time](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandInsert.lean)
using left permutivity. This concerns how to build the initial
row. After launch only Rule 30 acts.

The western background is the original period 65 beginning at
site −6, with the same absolute phase for every program length.
The period shifts by eight places per tick. To see why extending
a header cannot disturb the period arbitrarily far, read an
output row from east to west. The Rule 30 inverse needs only the
last two input bits. Three output bits `010` force a one. The
fourth bit forces its complement in the next inverse position.
All four possible incoming pairs now agree. This motif occurs
in the period, so reversing a single tick adds at most 68
exceptional sites. [The full bound](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandBackground.lean)
is at most 5+545n western sites outside the common period for
n instructions. The east is eventually blank for finite W.

## Preserved information and limits

For any known number of instructions, the entire eastern word
at release uniquely determines the initial word **and every
instruction**. Each H is invertible on finite words by reading
from the highest bit down. The low nine bits then recover the
instruction. The same uniqueness remains true at each later
ordinary turn.

Compare two runs with the same input, identical commands before
step k (numbering from one), and opposite polarities at step k
in the same mode. The rightmost differing site at every tick
T from 8k onward is T−9k. Even the remaining command lists may
differ.

Reading this stored history by inversion is an external
calculation. The commands themselves are prepared in advance.
The construction still needs a physical way to use the growing
history for arbitrarily deep, data-dependent reads and writes
and to signal a simulated halt.

## Replay

The Python encoder reconstructs the headers from scratch starting
with the nine instruction bits. It uses only a zero eastern
reference and checks all 60 headers across all 128 contexts.
The deep AVX-512 run verified every bit of the register during
256 commands and 256 ordinary turns. The launch used 16,589
western sites and the final eastern length was 4,639. Toggling
commands 1, 129 and 256 separately gave last differing lanes
4,599, 3,447 and 2,304. On a separate six-command run a lone
high at site 2,048 changed the returning contact first at turn
1,555. At turn 1,588 only the sensitive first gate input
differed. These dates are numerical checks.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandRetain
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_command
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_command --deep
```
