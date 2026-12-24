# The first answer comes back and controls another register

A [generated record](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepth.md) makes a
[conditional write](PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRange.md) behind a 39-cell controller.
At every sufficiently deep marker, that answer reappears on its
original moving cell as the controller resets, either immediately or
one tick later. It can come back inverted. The delay and polarity are
the same for **every input and every visit at this depth**.

The returned bit then participates in a two-tick operation. Three
cells return to their entering values, and the fourth feeds its new
value into the next operation. One fixed seed produces arbitrarily
deep markers with arbitrarily long runs of these operations.

## What is written

Depth i at tick t means physical site t − 26 − i. Take an epoch
length P = 8192 × 2ʳ. Let d be the first positive depth holding one
at tick P, starting with zeros west of the controller. At the start
S = (2n+1)P of any odd epoch the same marker is high. Set T = ⌈d/2⌉.

| Depth | At S | At S + T + 1 | At the return |
| --- | --- | --- | --- |
| d | Marker 1 | | 0 |
| d+1 | Payload U | Comparison | E, a copy of U up to polarity |
| d+2 | Operand X | W = X XOR U | B, a copy of W up to polarity |
| d+3 | | | Y |
| d+4 | | | Z |

The return is at **S + P or S + P + 1**. The first answer W is
strictly earlier. All cells in the table follow uninterrupted
Rule 30 evolution. Y and Z are the actual states there at the
return. No claim is made that they kept their values from S.

## How a reset transports the answer

The region through the marker, going east from depth d, is identical
at all these starts. Thus the payload at elapsed time t is U XOR
a fixed bit m(t). The operand at t is X XOR fₜ(U) for some one-input
Boolean function fₜ. The offsets can be calculated using just the
eastern region and two possible payloads.

At time S + P the marker is low. If fₚ(0) and fₚ(1) differ,
X XOR fₚ(U) already equals W up to polarity. If they agree, the next
tick adds U XOR m(P) to the operand, again giving W up to polarity.
This choice of observation never changes the row.

## The next operation

When the two sites just before E are zero, the four registers take
the following step in moving coordinates.

```text
E' = E
B' = B XOR E
Y' = Y XOR (B OR E)
Z' = Z XOR (Y OR B)
```

During two consecutive such steps, E, B and Y return. The fourth
cell becomes

```text
Z'' = Z XOR (E AND [B = Y]).
```

This is a reversible controlled toggle. If E is high, B determines
whether to keep or invert Z for either fixed Y. Every additional
pair of ticks repeats the operation on the updated Z. For any k
with 4k + 1 < d the blank gap guarantees at least k such pairs.
The entire run finishes before the next odd epoch.

## What the quantifiers give

* **One orbit.** Start the controller once with a blank western
  extension. For any depth bound and any requested number of pairs,
  a suitable rank exists, with the same read and return law on every
  odd epoch. The inputs and hence the actual changes are whatever
  the evolving row supplies. The theorem does not require each rank
  to toggle.
* **All inputs.** For a selected rank vary only four initial bits
  at depths d+1 through d+4. At every visit these 16 rows realize
  each quadruple E,B,Y,Z exactly once. Each row reproduces that
  same quadruple 16 visits later. A prescribed quadruple may need
  a different preparation for a different visit.

The depth choice and the time and polarity calculation are still
external. The result does not implement an instruction for choosing
the next record or a general halting test.

## Checks

With both controller pins low the first marker has d = 7. At tick
16,384 the unmodified extension supplies 1111. The target Z toggles
to zero in two ticks. For rank one the depth is 8. The answer
returns at tick 32,769 with inverted polarity. These are finite
examples.

The [native replay](bobbin_logic_depth_carry.py) samples complete
physical cones and checks both ticks of every short operation.
The full run covers 19 controller and rank settings, each with
16 input assignments. For ranks zero through two it also checks
the same states after 32 epochs.

```sh
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_depth_carry --full
python3 -m unittest tests.python.bobbin.test_bobbin_logic_depth_carry
lake build Rule30.BobbinLogicDepthCarryResult
```

* [Offsets](../../../Rule30/BobbinLogicDepthCarryTrace.lean) · [strict ordering](../../../Rule30/BobbinLogicDepthCarryEarly.lean) · [return](../../../Rule30/BobbinLogicDepthCarryReturn.lean)
* [Blank interval](../../../Rule30/BobbinLogicDepthCarryQuiet.lean) · [controlled toggle](../../../Rule30/BobbinLogicDepthCarryWheel.lean) · [chains](../../../Rule30/BobbinLogicDepthCarryRun.lean)
* [All settings](../../../Rule30/BobbinLogicDepthCarryPins.lean) · [recurrence](../../../Rule30/BobbinLogicDepthCarryReplay.lean) · [unbounded depths](../../../Rule30/BobbinLogicDepthCarryResult.lean)
