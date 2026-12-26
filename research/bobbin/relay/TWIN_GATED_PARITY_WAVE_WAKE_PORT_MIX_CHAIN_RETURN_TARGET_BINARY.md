# All sixteen binary gates on the moving accumulator

[The first moving chain](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET.md)
reused an XOR result on the same orbit. A faster control sequence now
supports **any binary function** of the incoming accumulator b and a
separately chosen operand w. A gate takes 20 ticks and advances seven
moving lanes. Each additional gate uses 33 more sites of the initial row.

[Load](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryFace.lean) ·
[Selector](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryCode.lean) ·
[First write](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryMove.lean) ·
[Program](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryProgram.lean) ·
[Arithmetic through permanent storage](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryAssembly.lean)

## Where the calculation happens

Start from `110b` on lanes D through D+3 in the frame moving west one
site per tick. Use the two-bit command coding where the least significant
bit is D−2. For w = 0 supply `0003020000`. For w = 1 supply `0302000000`.
After ten ticks D through D+8 contain `110b1bb0w` for either b and any
initial data past b. Lanes D−13 through D−1 hold a selector for the
requested gate f. That selector depends only on the truth table.

At tick 11 the Rule 30 update at D+8 is k = b XOR w. At tick 20
D+7 through D+10 contain `110` and the bit f(b, b XOR k).
The [route lemma](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryTruth.lean)
allows k and the two following cells to vary independently. Thus
flipping only k would change the second argument while preserving
the original b. On every actual launch the output is f(b,w). Its
three preceding cells are ready for the next instruction.

The selectors and the moving incoming pairs all belong to the
same physical row evolution. Inversion of the eastgoing edge determines
the initial patch. No inputs arrive from outside after launch.

## Composition and scope

`Binary.selectableAssembly` starts with the normalized conjunction
of an arithmetic comparison and a designated lower-word bit. Both
original load samples, a finite unary program, every binary step
and the final recurring tap and NOR are proved together. A fixed lower
word, gate list and operand list give the same western patch for
both arithmetic choices. As before, append up to three identity
instructions to complete a multiple of four and keep the same absolute
western period-28 tail and blank eastern tail.

The program and the fresh operands are prepared in advance. Each gate
takes only one bit from its predecessor. The launch compiler can mix
the encodings of different operands. This result establishes neither
independent literal projections for an entire program nor unrestricted
control flow. The recurring observations are external.

## Checks

In the [replay](bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary.py)
a hexadecimal digit m selects truth-table bit 2b+w, least significant
first. Thus 8 denotes AND, E denotes OR and 7 denotes NAND. The compact
AVX-512 replay used E786 on operands 0111 from tick 36985. The four
input alternatives gave columns 0001, 1110, 1110, 0001. The last was
stored at tick 37065. In separate diagnostic replays all 16 individual
flips of k gave f(b, NOT w), including cases where that value equals
the usual result. A deep launch used tap 214124, entered at 143992 and
stored 0001 at 144072 through 128 periods. AVX2 checked a sequence
using all sixteen truth tables through tick 37305 and 64 periods.

```sh
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary --intervene
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary 0123456789abcdef 0101010110101010 --backend avx2 --rounds 64
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_binary --deep --rounds 128
```
