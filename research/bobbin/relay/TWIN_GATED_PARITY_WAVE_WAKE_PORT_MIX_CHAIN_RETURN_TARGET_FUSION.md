# From a computed count to a permanent register bank

A [finite countdown](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET_CLOCK.md)
now hands **both live digits** to the [period-three register
hierarchy](../logic_return/PrimeFork.md). One Boolean function of
the digits chooses the physical addresses of two higher registers.
A second, independent function writes the payload to the selected
second register. All 256 pairs of functions have programs with the same
duration and fixed background. The subsequent counter and conditional
updates recur forever on that same Rule 30 orbit.

[Address and payload](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFunctions.lean) ·
[Growing hierarchy](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionHierarchy.lean) ·
[Zero-controlled update](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionZero.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion.py)

## What the orbit does

Use time t for arrival of the normalized block `110u` at D. Prior
to this, an arithmetic debit and an independent lower word give
u = j AND a, with j the normalized decision and a the selected lower
bit. The capacity and lower-bit position can vary. For a fixed lower
word and operation, both debit alternatives share the entire western
control patch. An independent operand w and a gate f supply v = f(u,w).
Take f to project w for the full two-input square.

| Relative tick | Physical state |
|---|---|
| 95 | Digits u,v on moving lanes D+3 and D+26 |
| 195 | Twenty decrements completed, digits restored and all sixteen binary functions present simultaneously |
| 195 to 238 | The 44 incoming pairs for functions g,h |
| 239 | The western boundary now supplies `302` every three ticks indefinitely |
| 395 | Address selector C = g(u,v) and payload B = h(u,v) installed together |

The [short transfer](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBoard.lean)
uses `210233200` directly. It maps C = u and B = v, switches at 204
and installs both at 360. In all codes the low bit of a pair denotes
D−2, the high bit D−1. The [wall](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFrame.lean)
is actual material on the moving rays. One translation at initialization
provides the [fixed exterior](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionExterior.lean)
of bit i mod 36 of `0xcae2d4f46` at western site i, and zeros to the east.

After the transfer, number rays from D−6. A ray j is a physical cell
at site o + D − 6 + j − time in the translated frame. The first three
permanently protected addresses are

| C | Digit 0 | Digit 1 | Digit 2 |
|---|---:|---:|---:|
| 0 | 9 | 121 | 1706 |
| 1 | 9 | 115 | 6185 |

Digit 1 starts as B and complements every six ticks. Twelve ticks
after installation and every six ticks thereafter this bit drives
an inverted copy two rays farther east, followed by a conditional
reset on the next ray. Protected addresses increase without bound.
Every finite word of protected digits recurs arbitrarily late.
Each occurrence in the recurrence theorem also drives the copies
and resets at all its digits. The theorem gives observation times,
with no claim that the program chooses those words at will.

## A zero-conditioned operation

Choose g = 1 and h = NOR. Let z denote the zero predicate of u,v,
also present at D+30 at tick t+195. After the transfer and the
existing settling delay 213900, the following law holds every
twelve ticks. It is proved for all subsequent times in that progression.

| Ray | Current value |
|---|---|
| 115 | z |
| 6183 | z |
| 6184 | 0 |
| 6185 | E |

The very next update writes E XOR z at 6185. One tick later 6187
is its complement, then 6188 is cleared or complemented by the
computed result. At successive visits E alternates. The initial
phase of E in this version comes from the orbit. The later z is
proved equal to the earlier zero flag. This does not establish that
the particular D+30 cell alone causes it.

The initial operations are finite and compiled. The recurring
operations use the dynamics of the selected bank. A program that
keeps generating new instructions remains open. The zero flag is
a physical input to another update, with no intrinsic halt claim.

## Finding and checking the transition programs

The [SIMD search](return_fusion_search.cpp) tested all 268,435,456
length-14 commands. It tracked both possible values of each bit outside
the known 27-lane record and required a common exact 116-lane result.
It found 252 different output pairs in that search. Either append
ten three-tick clock cycles or prepend six five-tick cycles. The
former complements B and the latter complements the incoming high
digit before the command. Together these two 44-pair layouts cover
all 256 possibilities. The [kernel proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCheck.lean)
checks 64 disjoint 116-bit calculations in parallel on each of 16 pages,
including the final 156 autonomous ticks. It uses no search premise.

The native replay checks the exact 122-bit states for all 1,024
program/input combinations on both AVX-512 and AVX2. On the full
arithmetic launch with taps 30 and 118, the short transfer used XOR
with w = 1. The four runs installed selector column 0001 and payload
1110 at tick 37333, checked 1,024 further visits and the third-digit
flip through tick 110113. A deep launch including tap 214124 installed
0001 and 0001 at 144340 and ran through 217120. The zero-gate replay
used the long transfer, initialized at 37368 and checked the third
digit and its following two writes through tick 251313.

```sh
make preload_fast orbit_fast
g++ -std=c++17 -O3 research/bobbin/relay/return_fusion_search.cpp -o /tmp/fusion_search
/tmp/fusion_search auto 14 14 > /tmp/fusion_results
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --rebuild /tmp/fusion_results
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --library
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --library --backend avx2
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --gate 6 --rounds 1024 --far
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --gate 8 --deep --rounds 512 --far
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --gate 8 --pair f 1 --bank --far
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion
```

Each hexadecimal argument specifies truth-table bit 2u+v for the
two inputs in their displayed order.

## A separate input controlling the third digit

A [second launch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPaired.lean)
keeps the debit, operand, both gates and both exteriors, and adds one
binary timing choice. Let m ≥ 6153. Begin the 44-pair command at
t + 195 + 20m for timing bit 1, or sixty ticks later for timing bit 0.
Until then the `30002` pairs continue. Both rows use the same physical
origin and agree on the entire initial half-line starting at
o + D − 2t. For each choice the two debit alternatives agree strictly
west of that point.

The [synchronization proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFill.lean)
starts at the 27 known lanes at t + 95. Each full twenty-tick cycle
restores the two digits. In a checked periodic extension, every ray
from D+26 through D+6178 goes high during the cycle. That high bit
overwrites the unknown successor using only the known prefix. This
extends the synchronized region by at least one ray per cycle to
6180 lanes. Thus the two launches have identical command inputs all
the way through the more distant third digit, whatever was originally
farther east.

At the shared date T = t + 395 + 20(m+3) + 213900 the early launch
has undergone ten extra six-tick updates. This preserves C and B
and complements E. The
[physical zero gate](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionBit.lean)
therefore has the following law at T + 12j for all j and timing bits i.
For each arithmetic input there is a common phase e such that

- 6183 contains z = NOR(u,v), the same value as D+30 at t+195.
- 6185 contains e XOR i XOR (j mod 2).
- The next tick writes e XOR i XOR (j mod 2) XOR z at 6185,
  followed by the copy and conditional reset.

This gives a separate bit that reverses the third input and result.
The baseline e may depend on the live arithmetic pair and the program.
One timing choice leaves both commands intact and does not create
an additional independently programmable Boolean function.

For a shorter native replay, start at the exact synchronized word
proved in Lean. Supply 100 or 160 more ticks before the command.
For selector 1 and NOR, in input order 00,01,10,11, AVX-512 observed
E columns 1000 and 0111 for the early and late choices at the common
bank date. Every tested next write therefore put 0 or 1 respectively
at 6185. The [absolute calibration and transfer to a fourth digit](TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET_FOURTH.md)
are now proved in Lean. A second family of 16 calibrated commands
keeps both lower inputs and selects an arbitrary binary function for
the next third-register write.

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --phase --bank
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain_return_target_fusion --phase --pair 0 1 --bank --backend avx2
```
