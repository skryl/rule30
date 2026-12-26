# Physical accumulator, independent targets and a moving XOR chain

[Return to a growing register](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN.md)
prepares an arithmetic-controlled accumulator on four consecutive lanes
`110b`. Two Lean constructions use that actual bit to write other storage.
Both cover arbitrary finite programs on one orbit and the indefinite readout
of the stored bit after the final instruction.

[Independent targets](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetControl.lean) ·
[Two-bit counter](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetCounter.lean) ·
[Transfer](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFlight.lean) ·
[Moving chain](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetSeries.lean) ·
[Launch and return](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetAssembly.lean)

## A separately loaded target

Read lanes in increasing order with lane D at physical site
`origin − t + D`. Let F be the three-tick flip and I the three-tick identity
from the original instruction set. For target w, choose C = F for 1 or I for 0.
Issue

    C I F C F F F

After 21 ticks the nine lanes D through D+8 are `110b1bb0w`, regardless of
the initial five cells after the accumulator. The next genuine Rule 30 update
on D+8 is `b XOR (0 OR w)`. This target is present in the row before it is
modified. Every further target slot has the same duration and uses the same b.

In the last slot a zero pair on D−2,D−1 gives exactly the next nine-lane state
with b replaced by its complement and w replaced by the XOR. Thus D+3 and D+8
carry the low and high digits of a two-bit counter. Supplying 12n zero pairs
before attaching the permanent register allows 12n+1 increments, including
the first increment after landing. Only b is guaranteed to recur in that
register. The counter duration is chosen before launch.

## Carry the write into a new instruction

An alternative continuation puts `11010` immediately west of the loaded
nine lanes. At tick 1 the XOR k is written to D+8 as above. At tick 6 the
four lanes D+7 to D+10 are `110k`. This transport works for either value
of the bit at tick 1, even if it varies independently of the other cells.
The first two cells of the successive shrinking dependency windows at ticks
1 through 5 are `00 11 00 11 00`. Neither the old b nor the new XOR is
needed in the construction of the next western control.

A complete operation now takes 27 ticks and advances seven lanes, a physical
displacement of −20. At tick zero this costs 47 more sites of the launch
between the original arithmetic source and the final attachment. The compiler
uses two sites per target-loading tick and five more for transport. It
computes this whole patch with a single debit alternative and uses the same
patch for the other alternative. Each operation starts on its predecessor's
actual output. Append up to three zero operands to make the number of slots
divisible by four. The final landing then retains the same absolute period-28
western background, the same tick phase and a blank eastern background.

## Lean results

`selectableProgram` chooses a pair of lower words for any one designated
lower tap. It covers every finite unary program, every nonempty list of
targets and every choice of counter duration n. The result includes the
physical counter observations and both recurring reads on that same row.

`selectableAssembly` uses the same arithmetic source and arbitrary unary
program, then a multiple of four moving operations. The theorem records
each incoming accumulator, all command pairs, every target before and after
the XOR, and the next aligned accumulator. `arrival` proves the five-tick
transport even with arbitrary data in the two following cells. `stageWest`
and `anchorWest` show that the entire western extension for a fixed lower
word is common to the two debit choices.

## Replay

Build `preload_fast` and `orbit_fast` first. From the repository root run

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target 010 --loops 4
python -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_relay 1011 --intervene
python -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_relay 10011 --deep --rounds 128
```

In the compact launch b is the conjunction of the normalized arithmetic
choice and lower-word choice. Read the four alternatives with the lower word
changing slowest, so b appears as `0001`.

| Experiment | Output columns in order | Landing tick | Stored |
| --- | --- | ---: | --- |
| Targets 010, 49 increments | 0001, 1110, 0001 | 37093 | 0001 |
| Chain 1011 | 1110, 1110, 0001, 1110 | 37093 | 1110 |
| Deep chain 10011000 | 1110, 1110, 1110, 0001, 1110, 1110, 1110, 1110 | 144208 | 1110 |

Each main replay uses one unchanged launch per input. The optional diagnostic
performs separate counterfactual runs, each flipping exactly one intermediate
write after its tick. All 16 single-bit interventions on the compact chain
complemented the final stored digit and its readouts while preserving all
lower landing cells. The deep run uses taps 30, 118 and 214124. A separate
AVX2 run with operands `1010100010100001` reached tick 37417 and retained
`0001` through 64 periods.

The chain computes parity of a prepared operand stream with a generated seed.
It still lacks an autonomous unbounded instruction supply and independent
unbounded counter updates. The permanent samples are external observations.
There is no physical halt event here.
