# A sequence of gates on adjacent eastbound lines

On the [same generated register](TWIN_GATED_PARITY_WAVE_WAKE.md),
every finite prefix of taps admits an ordered sequence of actual
writes along **two adjacent right-moving lines**. Each gate accepts
a fresh operand. The exit of each gate travels along its line to
the control of every later gate on that line with an intervening
XOR correction. One line and one sampling phase support unboundedly
many targets with a nonlinear dependence on earlier gate results.

[Main theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusTrain.lean) ·
[Gate geometry](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusFrame.lean) ·
[Fresh data](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusFresh.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_wire_bus.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_wire_bus.py)

## One frame

Start a frame at tick U. Write a tap address as d = 2e + p,
where p is zero or one. At tick s = U + e, observe the sites
s + H through s + H + 2, with H = O − 2U + p − 2. These are the
control, guard and old tap value. The guard is zero. One tick
later the same eastbound line H carries their XOR, and H + 2
carries a complemented copy of the old operand. All taps of
the same parity share H. Between gates the intervening Rule 30
updates [contribute an XOR correction](TWIN_GATED_PARITY_WAVE_WAKE_WIRE.md).

Every four ticks start another frame. Across 2ⁿ frames the first
n operands realize all n-bit words exactly once. This stays true
if any subset of them is replaced by their respective results.
Two frames separated by 2ⁿ frame starts agree on the entire
four-cell strip at every earlier tick up to rank n. At that gate
the control still agrees and the fresh operand is opposite. The
proof establishes the stronger statement that the entire region
west of that moving tap agrees at corresponding times.

There is also a separate contrast test. Change just site H of
the initial row. This reverses the incoming controls and outgoing
results on that whole line while preserving all its operands,
guards and copies. The contrast need not preserve the other
line or subsequent frames. Both initial rows evolve autonomously.

## Nonlinear dependence

The odd control parity used in the [single-date gate](TWIN_GATED_PARITY_WAVE_WAKE_WRITE_FACE.md)
persists under arbitrary fixed per-tap read delays. In particular
the earlier **emitted** values work as input coordinates. At a
suitable phase, choose any two earlier results and fix all the
others to one background word. Up to fixed input polarities,
the later line carries their AND or NAND. The old target can be
varied independently, supplying all eight cases of a controlled
controlled NOT. The observation phase stays suitable for every
later complete window. Among the eight combinations of lane and
phase, at least one supports an unbounded set of such targets.

These restrictions can use different visits and different fixed
words. All input combinations occur during ordinary evolution.
Choosing visits does not program the sequence or prove the gates
compose as arbitrary Boolean circuits. Longer sequences can need
later starts. The proof gives no single infinite characteristic
traversing the whole settled register and no autonomous halt test.

## Checks

The AVX-512 replay found taps 30, 118 and 214124. At frame start
534756 the delays are 15, 59 and 107062 ticks. All three use one
line. Their odd phases are {0}, {0,1,2} and {1} respectively.
In phase 1 the third control has truth table `0010` in increasing
word order, first tap least significant. The same table holds
for each of the four ways of choosing operands or results at the
first two gates. Changing initial site −1049488 reverses the
entire selected line in that frame. The replay checked all 32
starts and every intervening tick on both lines.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusTrain
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_wire_bus
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_wire_bus --deep
```
