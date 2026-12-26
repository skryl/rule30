# A computed NAND controls the next multiplexer

A fixed six-command [WestEight cycle](TWIN_GATED_WEST_EIGHT_LOOP.md)
routes the result of one round to two physical inputs of the next.
The first launch uses three independent positive bits. The third lies
outside the light cone of the first result. All later operations
take place on the same Rule 30 orbit.

## The two-round branch

Use the cycle **3, 4, 6, 6, 3, 5** forever. Write the finite eastern
word low bit first, starting at site zero. For Boolean inputs C, D,
E and any nonnegative integer v, load

```text
W = 0x9baca4d5 + 2^5 C + 2^11 D + 2^35 E + 2^63 v.
```

Changing one input changes exactly one initial cell. The western
controller is fixed. At tick 8t, pin i means site i−t. Let Z denote
NAND(C,D).

| Tick | Physical cells | Result |
| ---: | --- | --- |
| 16 | pins 0, 4, 6 | 1, 1, C |
| 24 | pins 0, 2, 5 | C, 1, D |
| 32 | pin 0 at −4 | Z |
| 64 | pins 0 and 6 | both NOT Z |
| 64 | pin 4 | C AND D AND NOT E |
| 72 | pin 0 at −9 | 1 if Z, otherwise NOT E |

The last bit is NAND(C,D,E). The cone of site −4 at tick 32
ends at initial site +28. Input E at +35 cannot affect that result.

The [return proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicBranch.lean)
checks more than equality between observations. Take the actual
higher cells of the tick-32 word. As a Boolean function of the low
cell a, the next four transfers produce **NOT a** on pins 0 and 6
for either argument. The physical proof substitutes the actual low
cell using `Return.unchanged`. No intervention, readout or additional
input is part of the run.

## A fourth operand on the same cycle

A [second launch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicFour.lean)
uses the same controller. One additional input site suffices for a
third round of operation.

```text
W = 0x124998664d5 + 2^5 C + 2^11 D + 2^29 E + 2^52 F + 2^113 v.
```

The [cascade theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicFourRun.lean)
gives the following observations.

| Tick | Physical cell | Value |
| ---: | --- | --- |
| 32 | −4 | NAND(C,D) |
| 64 | −2 | C AND D, the selector |
| 72 | −9 | NAND(C,D,E) |
| 80 | −10 | C AND D AND E |
| 112 | −8 | C AND D AND E, the selector |
| 120 | −13 | NAND(C,D,E), the enable |
| 128 | −16 | NAND(C,D,E,F) |

The complete eight input cells of the commands starting at ticks 24
and 72 are independent of F. For C=D=E=1, changing F alone changes
the input byte at tick 120 from 224 to 192. They differ solely on
pin 5. The earlier enable is low in this case. As a Boolean function
of the tick-80 contact a, fixing all higher cells, the tick-128 result
is (NOT a) OR (C AND D AND E AND NOT F). The physical proof
uses the generated AND as a. This identifies an actual conditional
dependence without requiring a reset between rounds.

## A fourth round

A [five-site packet](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicFifth.lean)
runs one round longer on the same 346635 controller, still with
one positive launch cell per bit.

```text
W = 0x1fce18998664d5 + 2^5 C + 2^11 D + 2^29 E + 2^38 F + 2^63 G + 2^155 v
```

Write H for C AND D AND E. At ticks 32, 80 and 128 the contact
values are NAND(C,D), H and NAND(H,F). The next round gives
**H AND NOT (F AND G)** at tick 176. The new bit G can change
this output only when all four previous inputs are high. The
complete eight-cell input to the tick-160 multiplexer is
independent of G. In the all-high case, the final command result
as a function of the tick-128 contact a is a OR NOT G. These
properties hold for every higher suffix v.

## Why the selection works

On every eastern word, commands 3 and 4 in succession restrict the
low byte to a set of 31 possibilities. The next command 6 is
exactly the following multiplexer on this set.

```text
A = pin 0     B = pin 4     C = pin 6
Y = if C then B else NOT A
```

Eight ticks later, Y is the new pin 0. The following command 6 reads
it and two other cells. If the new pin 2 is high, this command computes
NAND(Y, pin 5). High A and B guarantee the enable. The full action
when disabled is also [proved](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicEnable.lean).
The [kernel certificate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogic.lean)
allows every assignment on the unseen eastern cells at each step,
so these identities apply at all rounds. They also apply when
additional data remain in v.

## All assignments on a single orbit

The distinct cycle **3, 4, 6, 6, 7, 5** provides a short test of both
modes after startup. Give this cycle a completely blank east. The
[visit theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicVisit.lean)
checks that the same row exhibits all eight triples (A,B,C) in
rounds 1 through 26, with round zero omitted. It also exhibits
all eight combinations of Y, the second operand and the enable
in rounds 1 through 20. At ticks 696 and 2904 the complete command
input bytes are 183 and 182. They agree on seven inputs. Only the
returned Y differs. The physical outputs eight ticks later are
zero and one.

[Positive inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicPins.lean)
can separately load any triple in the first round of this cycle.
The word is 58640 + 5A + 576B + 32C with arbitrary data beyond
the first 21 sites. A second loader uses 3285 + 32C + 4096D and
permits an arbitrary suffix after 29 sites. For D high a change to
initial site +5 alters just Y within the eight inputs to the NAND.

## Scope and reproduction

Both [controllers](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicClock.lean)
gain 54 cells per round, preserving the launch information. The west
is ultimately periodic for each chosen cycle. The tests generate
only the prefix of that fixed west inside the exact observation cone.
Both AVX-512 and AVX2 checked all register bits through 256 rounds on
the blank launch, reaching 13,824 bits. The [replay](bobbin_relay_rail_twin_gated_west_eight_logic.py)
also checks all 8, 16 and 32 assignments of the three successive input formats.

The conditional gate law holds indefinitely. The independent
input computations cover a bounded number of rounds. It
remains open how to supply arbitrarily many independently selected
future operands to this mechanism and to implement a physical halt
test. Recovering stored history by external inversion would not
supply that missing access.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicVisit Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicFifth
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_logic
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic --deep --backend avx512
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic --deep --backend avx2
```
