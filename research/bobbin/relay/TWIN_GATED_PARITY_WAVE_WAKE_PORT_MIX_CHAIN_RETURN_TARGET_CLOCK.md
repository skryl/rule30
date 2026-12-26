# A physical countdown with a reusable zero flag

The [moving binary gates](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET_BINARY.md)
can now seed a two-bit counter. The low bit b survives while the high bit
becomes any chosen f(b,w) of b and an independently chosen w. Rule 30
then decrements the pair modulo four every five ticks. A raw zero flag
feeds a further physical update. There are two launch theorems with
different strengths.

| Launch | Source of b | Exterior and lifetime |
|---|---|---|
| [Generated](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockProgram.lean) | Computed conjunction of the normalized arithmetic decision and a selected lower bit | Period-28 west, blank east. Choose a finite duration, then store the low bit at a permanent recurring tap. |
| [Autonomous](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockAuto.lean) | Single literal input, site 3 | Fixed period-32 west, blank east. The same finite seed decrements forever. |

Each launch uses one ordinary Rule 30 orbit. The autonomous construction
does not yet incorporate the arithmetic input computation. The generated
construction still requires the clock duration at compile time.

## Where the bits are

At time t, lane D+i denotes physical site o−t+D+i. Write u for the low
digit at D+3 and v for the high digit at D+26. For an incoming command,
the low bit of its code is D−2 and the high bit is D−1.
The [record](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockCode.lean)
has 27 lanes. With incoming pairs 3, 0, 0, 0, 2, five ticks send
(u,v) to (¬u, v XOR ¬u). The same record format returns. Thus with
z = b + 2 f(b,w), after j decrements u + 2v = z − j modulo four.
The [masked simulation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockMask.lean)
proves independence of arbitrary unknown cells beyond the initial load.

After four decrements and on every subsequent decrement, the
[zero port](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockZero.lean)
has the following values on the same row.

| D+30 | D+31 | D+32 | D+32 one tick later |
|---|---|---|---|
| ¬(u OR v) | ¬u OR v | u AND v | v |

Rule 30 uses D+30 as the XOR input of the last write.
This zero flag is physically consumed. It does not halt the orbit.
[Both launch corollaries](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockOutputs.lean)
hold including the last generated decrement.

After twenty decrements the
[decoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockDecoder.lean)
makes all sixteen functions of u and v available **simultaneously** on
each counter row. In mask order 0 through F, reading mask bit u+2v,
the offsets from D are

```
2  30  44  38  40  5  53  41  32  29  3  74  26  31  46  0
```

In particular D+30, D+44, D+40, D+32 form four one-hot indicators
of values 0, 1, 2, 3. The decoder is also proved for the
[generated input](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockBank.lean).
Choosing which lane to observe is external. Further computation would
require a physical consumer.

## Building the two seeds

For the generated seed, time zero here means arrival of the normalized
`110b` block at D. Ten ticks produce `110b1bb0w`. Follow with 32
zero pairs, 13 gate-selection pairs and eight repetitions of the clock.
The first settled pair is at relative tick 95. After any 4k+1 more
decrements the low digit ¬b returns to a permanent tap. For each lower
word, the same western program works for both arithmetic alternatives.
All pairs are compiled into the initial row.

For the autonomous seed, sites 0 through 3 hold `110b`, with an
arbitrary finite suffix on their east. On sites −1 through −384 a
[fixed table](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockStock.lean)
chooses the launch by f and w alone. The western tail from −385
outward is `00101000100110101111011001011011` repeated. The loader
uses ¬w for the function f(b,w) = ¬w and w otherwise. The selector
takes 18 pairs here. The first settled digits are at tick 100.
The [western half-line](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockWall.lean)
in the moving frame agrees at ticks 100 and 105. Induction supplies
the clock forever without a growing initial program. Its value wraps
every four decrements. There is no unbounded integer register or
autonomous branching between instructions yet.

## Replays

In the [runner](bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock.py)
the input gate hexadecimal mask uses bit 2b+w. This convention differs
from the decoder's numerical counter order.
AVX-512 replayed all 64 autonomous launches for 2048 decrements through
tick 10341, and AVX2 checked 1024 through 5221. The generated compact
launch at taps 30 and 118 initialized the four alternatives to 2221 at
37068, performed 65 decrements and stored 1110 at 37393. The deep
launch including tap 214124 initialized 2221 at 144075, performed
513 decrements and stored 1110 at 146640. Both checked 16 further
tap periods. Separate diagnostic tests flip only the active zero signal
on each autonomous launch. The following D+32 changes from zero to one
in all 64 cases. No interventions are used in either construction.

```sh
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock --deep --gate 6 --loops 128
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock --autonomous 2048
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_clock --autonomous 1024 --backend avx2
```
