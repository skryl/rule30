# Generated commands and a fourth physical register

The [two-input transfer](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET_FUSION.md)
can use both generated bits as controls, accept a third independent input,
and send the result to a fourth physical bit. A single finite startup
suffices for arbitrarily many repetitions of the same operation. The
western background has period 36 and the eastern background is blank.

## Choosing a function

Keep the preceding notation for the two live arithmetic bits u and v,
the entry time t and the third input i. The 44-pair command begins
at t + 195 + 20m for i = 1 and sixty ticks later for i = 0, with
m ≥ 6153. The common bank time is T = t + 395 + 20(m+3) + 213900.
The physical ray numbered p is at o + D − 6 + p − time. In the following
table B is the register called `d` in the Lean statements.

| Selector C | C | B | E | F |
| --- | ---: | ---: | ---: | ---: |
| 0 | 9 | 121 | 1706 | 1152527 |
| 1 | 9 | 115 | 6185 | 5733981 |

[Sixteen commands](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionMenu.lean)
keep C = u and B = v. Choose a four-bit mask h with bit index 2u+v.
At T the third bit is (NOT i) XOR h(u,v). At T + 12j the same statement
holds with a = (NOT i) XOR (j mod 2) in place of NOT i.
For the program selected by
[`Menu.program`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSelect.lean),
h = f XOR AND for any binary function f. The actual updates of E give

- At +1, r = a XOR f(u,v).
- At +7, r XOR u XOR v.
- At +12, the original two controls and the opposite E.

The +1 and +7 results each drive a complemented copy followed by a
conditional clear. Taking h = 0 starts E independently and makes
the two operations XOR with AND and OR respectively. In particular the
second result at j = 0 equals i XOR NOR(u,v).
[`dualGateRun`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionRegister.lean)
relates this NOR to the generated zero flag at D + 30 and t + 195.
[`disclose`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCalibrate.lean)
also proves the earlier absolute calibration for selector 1, B = NOR
and h = NOR. Its first write clears the zero contribution, leaving NOT i.

## Where the writes go next

At S = T + 137615592 and every six ticks thereafter,
[`Fourth.runs`](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionExecution.lean)
gives an autonomous counter. C is fixed. Its value chooses all three
other storage locations. Each visit acts on their raw contents by

```text
B' = NOT B
E' = E XOR B
F' = F XOR NOR(B,E)
```

Consequently ((−B−2E) mod 4) + 4F decrements modulo eight.
The initial F may depend on the eastern data. The NOR law follows
from [six physical updates](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBorrow.lean).
At the guard two rays below F, the successive 24-bit control words
are 0xaed85a and 0xf282ac in the two branches, low bit first, rotated
by 6(B+2E) ticks at a visit. At offset +4 the pulse detects equality
of C,B,E. At +9 it detects their disjunction. F XORs each pulse.
The [finite return certificate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCanopy.lean)
and [propagation proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPass.lean)
cover arbitrary eastern continuations.

The path to F has two forms, each checked at all visits.

- [C = 0](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLow.lean).
  At +2 ray 1709 holds B AND E. At +5 it holds B XOR E. Both reach
  ray 1152525 unchanged 575408 ticks after departure.
- [C = 1](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLink.lean).
  At +1 the write to ray 6185 is E XOR B. Its complement reaches
  ray 5733979 after 2863897 ticks.

The intermediate guard at F−1 is low at arrival. The next tick
therefore writes the old F XOR the arriving bit. Both proofs include
the causal characteristic theorem for comparisons agreeing strictly
east of the departure bit. This comparison establishes dependence.
The actual orbit never receives an intervention.

A [separate command](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPulse.lean)
sets C = 1, B = NOR(u,v), E = NOT i. At S + 12j its next transmission
toggles F by i XOR NOR(u,v) XOR (j mod 2) upon arrival. The command
is independent of the generated inputs. The equivalence to the earlier
zero flag describes values. The characteristic proof begins at 6185.

These results give repeated generated control on a fixed finite
instruction schedule. They do not supply a writable program counter,
unbounded conditional branching, or an intrinsic halt signal.

## A separate fourth-bit choice

With m ≥ 11474105, [four launch times](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionQuartet.lean)
now realize every pair of third and fourth digits. Begin the very
same command at t + 195 + 20m + 60(1−i) + 120(1−j). Use the common
bank and settling dates above with m+9 in place of m+3.
Both original inputs and the fixed backgrounds stay unchanged.
The third digit is (NOT i) XOR h(u,v). For each i, changing j
complements F at every tick starting at this common date.
For the [direct NOR program](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFourZero.lean),
the high branch always launches (NOT i) XOR NOR(u,v) from E.
This controls the next remote write into either version of F.
All four versions agree on the entire initial data half-line.
The initial polarity of F for j = 0 remains unspecified. Choosing j
does not require computing that polarity.

The reason a longer startup works is a second periodicity.
A [kernel-checked extension](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLongWord.lean)
of the 30002 precharge returns after forty ticks through 5733976
rays. At an additional guard, D + 842374, the usual one-ray growth
argument cannot force the unknown following bit. Instead the
[alignment proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSlit.lean)
waits twenty ticks. If the actual following bit is low, the row has
reached the reference phase through that bit. If it is high, the
row matches the twenty-tick phase through that bit, so twenty more
ticks suffice. The remaining live lanes synchronize by growth.
As a result 120 ticks of extra precharge preserve the entire
relevant input to the command. That same 120-tick difference in the
302 clock represents twenty visits. It leaves C, B, E unchanged
and [reverses F](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionToggle.lean).

## Reproduction

From the repository root, with `make orbit_fast` complete, run

```sh
m=research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fourth
g++ -std=c++17 -O3 research/bobbin/relay/return_triple_search.cpp -o /tmp/return_triple
python3 -m "$m" --emit | /tmp/return_triple auto > /tmp/return_proposals
python3 -m "$m" --rebuild /tmp/return_proposals
python3 -m "$m" --menu --bank
python3 -m "$m" --zero
python3 -m "$m" --fourth 0 --flight --backend avx2
python3 -m "$m" --fourth 1 --flight
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fourth
```

The menu replays begin at the synchronized 6180-ray input. The long
flight tests begin at the certified periodic prefix just before F.
They check both initial F values through eight visits and, from F = 0,
each launch and arrival along the full characteristic. The Lean proofs
supply the intervening synchronization and settling arguments.
