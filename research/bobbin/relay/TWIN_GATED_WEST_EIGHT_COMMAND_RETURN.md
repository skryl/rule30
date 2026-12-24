# A distant half adder feeds a second gate

A first instruction stores one bit u. A second input v initially
occupies site +1024 on the east. On the same autonomous orbit
these signals reach a literal half adder. A third independent
bit z complements the carry when requested. After program
release the first ordinary [WestEight](TWIN_GATED_WEST_EIGHT.md)
gate uses the retained v to select that modified carry.

[Inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnInputs.lean) ·
[Meeting](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnAdder.lean) ·
[Physical XOR relay](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnSend.lean) ·
[Second gate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnAgain.lean) ·
[Replay](bobbin_relay_rail_twin_gated_west_eight_command_return.py)

## One launch

Use the [western command encoder](TWIN_GATED_WEST_EIGHT_COMMAND.md)
with 715 instructions in the replay's numbering.

```text
4+u    712 copies of 4    5    8+z
```

The eastern word is blank except for v at site 1024. Changing v
changes exactly one initial cell. The western patch depends only
on u and z. For fixed v and z, after eight ticks the **entire
rows** for the two choices of u differ only at site −1, which
holds u. There are no subsequent interventions.

At tick 5712 the sixteen cells from site −714 eastward have the
following little-endian values, verified by kernel reduction.

| u | v | Word |
|---|---|---:|
| 0 | 0 | 950 |
| 0 | 1 | 55142 |
| 1 | 0 | 38081 |
| 1 | 1 | 22930 |

## Local arithmetic and reuse

At tick 5714 a strip of seven cells begins at −713. The next
tick of Rule 30 produces the inner five cells as shown. A is
the carry u AND v, S is the sum u XOR v and D is (NOT u) AND v.

```text
site       −713   −712   −711   −710   −709   −708   −707
tick 5714    1     ¬v     ¬u     ¬v     ¬v     ¬u     ¬u
tick 5715           A      D      S      D      S
```

At that same tick 5715 the eight cells immediately west of
the carry pack 21−z. For **any** row with this byte west of
a bit b, five Rule 30 ticks place b XOR z three sites west of
b. The proof checks all sixteen cases of z, b and two other
eastern neighbors. The following cells cannot enter the cone.

At tick 5720 the program has released the ordinary controller.
Starting at its contact, site −715, the six physical inputs are

```text
A XOR z      NOT A      0      NOT v      NOT u      u AND (NOT v)
```

The ordinary gate puts (A XOR z) AND v at site −716 eight ticks
later. This equals (u XOR z) AND v. In particular, when u=0 the
six inputs reduce to `z 1 0 ¬v 1 0`. Thus all four combinations
of the changed carry and the retained control occur while the
other four physical pins stay fixed.

The facts concern a specific distance and a finite list of
instructions. The original feedback and growing register continue
indefinitely, but there is no proof of another such half adder
on demand, general unbounded memory access or a halt signal.

## Checks

The [five tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight_command_return.py)
cover the commands, first stored bit, local relay, 25-bit cone
and isolated inputs. Native AVX-512 replay checks direct samples
from the encoded initial rows on all eight launches,
including 4096 ordinary turns following release.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandReturnAgain
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_command_return
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_command_return --later 4096
```
