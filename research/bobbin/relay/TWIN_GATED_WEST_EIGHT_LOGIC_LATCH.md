# A register controlled repeatedly by the growing eastern word

A single [WestEight cycle](TWIN_GATED_WEST_EIGHT_LOOP.md) runs a
nonlinear register operation every 128 Rule 30 ticks. It brings the
previous answer to a contact and uses two other cells of the running
register to decide the next answer. The controller stays identical
throughout. No external action or future command choice is required.

[Physical recurrence](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchRun.lean) ·
[Gate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchGate.lean) ·
[Four literal inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchChain.lean) ·
[Replay](bobbin_relay_rail_twin_gated_west_eight_logic_latch.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_west_eight_logic_latch.py)

## The running gate

Repeat **2720023636363636**, one command every eight ticks. Let
t = 128k and p = 3−16k. Denote the actual row by r(t,p).
For every k starting from zero the following observations hold
on an armed launch.

| Tick | Site | Contents |
| ---: | ---: | --- |
| t | p | Previous answer x |
| t+48 | p−9 | x |
| t+48 | p−1 and p+2 | Generated bits a and b |
| t+64 | p−6 | y = (NOT x) AND (a OR b) |
| t+128 | p−16 | y at the next register boundary |

The eastern word grows by exactly 144 positions per operation.
Every initial bit is retained in the sense of injectivity. The
proof of the table needs no external decoding. It applies to every
finite tail after the first seventeen cells of an armed launch.
For this cycle the western half has a common eventually periodic
background independent of all the eastern data.

For example, write the integer 41918 low bit first starting at site
zero, followed by zeros. The first five operations of this one orbit
have [these inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchVisit.lean).

| Operation k | x | a | b | y |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 1 | 0 |
| 1 | 0 | 1 | 0 | 1 |
| 2 | 1 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 | 0 |
| 4 | 0 | 0 | 1 | 1 |

All four assignments to x and the generated disjunction occur.
The recurrence is unbounded. This five-operation observation does
not guarantee that particular inputs recur infinitely often.

## Independent inputs

For a [direct launch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchInput.lean)
use the word 63166 for x=1 or 65302 for x=0. Add 2^20 d and any
multiple of 2^54. Sites 3, 5 and 7 contain x. Sites 8 and 11
contain NOT x. Site 20 contains d. At tick 48 the three physical
inputs are exactly (x,0,d). At tick 64 site −3 and at tick 128
site −13 each hold (NOT x) AND d.

For a positive projection, [start two commands earlier](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchStart.lean)
on the same cycle. Use the phase beginning **3627200236363636**.
For independent bits u, v, d, e and any nonnegative z load

~~~text
W = 35464939778 + 2^2 u + 2^4 v + 2^17 d + 2^32 e + 2^180 z.
~~~

Changing one operand changes exactly its one initial cell on the
entire row. The [computed disjunctions](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchWire.lean)
are d and e at the first two visits.

| Tick | Site | Contents |
| ---: | --- | --- |
| 16 | 1 | x = u AND v |
| 64 | −8, 0, 3 | x, (NOT x) AND d, x AND d |
| 80, 144 | −5, −15 respectively | y = (NOT x) AND d |
| 192 | −24 | y |
| 192 | −16, −13 | Their disjunction is e |
| 208, 272 | −21, −31 respectively | (NOT y) AND e |

From tick 16 onward the same indefinite gate law applies, with t
and p replaced by 16+128k and 1−16k. Later disjunctions are supplied
by the orbit. Arbitrary independent control of all later operands
has not been established.

## A distant site reaches two successive gates

Use the original phase **2720023636363636** and an eastern word
805041854 + 2^1165 d. Only site +1165 varies. Through operations
zero to 45 the three sampled inputs agree at every visit for the
two launches. At operation 46 a single generated pin changes.
At operation 47 the two generated pins agree again. Only the
previous register answer differs among the three gate inputs.

| Operation | Tick of the three inputs | (x, a, b) | Result |
| ---: | ---: | --- | --- |
| 46 | 5936 | (0, NOT d, 0) | NOT d |
| 47 | 6064 | (NOT d, 0, 1) | d |

The [two-orbit comparison](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchFar.lean)
uses one unchanged Rule 30 run for each initial value. Other
cells can differ too. This proves a specific long-range response
and its immediate reuse. Unbounded selective access remains open.

## Two distant sites supply consecutive operands

Keep the same phase and replace the eastern word by

~~~text
W = 805041854 + 2^1079 d + 2^1084 e.
~~~

The [second launch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchDual.lean)
changes exactly two sites when both inputs vary. All four rows
agree on the sampled triples for the first 46 operations. At
operation 46 the register is low and the disjunction is NOT d.
At operation 47 the register holds NOT d and the independently
generated disjunction is NOT e. At tick 6144 site −765 holds
**d AND (NOT e)**. The same autonomous controller remains active.

## How the register closes

There are three [sets of seventeen-bit prefixes](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicTrio.lean).
Each fixes a low byte and specifies a bit mask of allowed nine-bit
extensions. Starting in A, B or C, the two commands 3 and 6 have
the following effect regardless of all higher bits.

| Mark | Size | Low byte | After 3 | After 3,6 |
| --- | ---: | ---: | ---: | --- |
| A | 34 | 243 | 177 | A |
| B | 31 | 190 | 87 | C |
| C | 20 | 22 | 207 | B |

The latch uses B for one and C for zero. Both are armed. For each
command, the [packed test](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicBand.lean)
covers all 65,536 choices of the nine extension bits and the seven
new eastern bits. Allowing these seven inputs to change freely
at every turn proves a stronger closure property than required for
a physical orbit. In a replay they always come from the actual row.

After the [six commands 272002](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatch.lean)
the 59 possible prefixes in the certificate agree on the contact
within each starting mark. Using positions 0, 8 and 11 groups them
by the answer y. Two further commands already expose y at pin 5.
The full ten-command suffix returns to
[C](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchClear.lean)
or [B](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchRaise.lean)
accordingly. Induction now applies on the same orbit.

## Separately programmable NOR

Two equal-duration operations on the same B,C register implement
a [NOR accumulator](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicReset.lean).
Use 363636 for an input zero and 123836 for one. The former toggles
the bit three times and the latter clears it. Start with commands
36 on an eastern word 2306 + 4u + 16v + 2^17 z to load u AND v.

An [arbitrary finite operand list](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicScript.lean)
uses the common period-65 background, then any finite commands and
ordinary WestEight thereafter. This western encoding can mix
different operand choices. An [infinite finite-state schedule](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicTrioRun.lean)
uses an eventually periodic western controller which can depend
on the schedule. Its inputs are prearranged. The autonomous latch
above instead uses one fixed command sequence on all launches.

Neither construction supplies an unbounded programmable memory or
an intrinsic halt signal. All reported pins are moving observations.

## Reproduction

The native checks cover all four signed assignments, all sixteen
positive assignments with a nonzero upper tail and 32 scripted NOR
steps. Both engines verified the six distant launches through tick
6144 and 128 autonomous operations starting
from 41918. They gave 40 high register readings at operation starts
and an eastern width of 18,448 bits after the last operation.
The infinite controller is generated over the complete required
light cone in these finite checks.

~~~sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchChain
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_logic_latch
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic_latch --deep --backend avx512
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic_latch --deep --backend avx2
~~~
