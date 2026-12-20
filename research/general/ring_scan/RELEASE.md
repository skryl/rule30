# Reusing generated operands on a growing list of gates

A [22-cell station](LINK.md) combines one computed bit with the output
of its neighbor. Give the strip extra space and it can reveal a new
station at each visit. A station keeps its own AND result at the same
address on every later visit. Each time, it applies its gate to that
operand and a new running value.

All the visits take place on **one unmodified Rule 30 orbit**. The
number of visits, operands and functions are chosen when preparing
the initial row. The required space is very large.

[Station](../../../Rule30/RingReleaseSweep.lean) ·
[Initialization](../../../Rule30/RingReleaseSweepPins.lean) ·
[Physical reads](../../../Rule30/RingReleaseSweepPhysical.lean) ·
[Diagnostic](../../../Rule30/RingReleaseSweepEdit.lean)

## A three-visit example

Order the stations by the date they join. Each visit starts the
running value at zero and works from the newest station down to
station zero. Let the operand be one at each address. Choose XOR
at 0, AND at 1 and OR at 2.

| Visit | At 2 | At 1 | At 0 |
| --- | --- | --- | --- |
| 0 | | | 0 XOR 1 = 1 |
| 1 | | 0 AND 1 = 0 | 0 XOR 1 = 1 |
| 2 | 0 OR 1 = 1 | 1 AND 1 = 1 | 1 XOR 1 = 0 |

On a copy at the start of visit 1, clear **only** the newly generated
one at address 1. It makes no difference to the result on that visit.
At visit 2 the new running input is one, so the changed AND now
outputs zero and the final XOR returns one. The mask test in Lean
works for any subset of active operand cells after any number of
arrivals. It constrains the entire infinite row at the edit date.

The calculation uses the stored operands again on each visit.
It does not require the previous final XOR to be an input to the
next visit. The incoming value on each visit comes from the newer
stations on that visit.

## How a gate waits

As in the [scan construction](README.md), ray i means site t−i
at tick t. Write G for the forward step in that frame and S for
its inverse. The logical word for a station with delay d, inputs
x,y and gate g has the following fields, in ray order.

| Field | Width | Bits |
| --- | ---: | --- |
| X | 3 | NOT x, 0, 0 |
| Gap | 3d | zeros |
| Y | 9 | 0, 0, NOT y, 0, 0, NOT y, 0, 0, 0 |
| Gap | 3d | zeros |
| Trigger | 1 | 1 |
| Gate | 8 | [g's word](LINK.md#what-to-put-on-the-tape) |
| Padding | 2d + 4 | zeros |

Starting with cold carry, S writes x AND y at the trigger and
ends the word cold. In the next scan the stored trigger controls the
[gate](../../../Rule30/RingReleaseSweepTransfer.lean). Each three-zero
gap unit preserves both scan states at the chosen boundaries.

The **initial** record is G applied d times to the logical word
in isolation. By locality, each initial cell can depend on x,
on y, or on the gate, never on a pair of those fields. To execute
a length n program, lay these records in order n−1 down to zero.
The exteriors are blank. No AND is evaluated during installation.

For the exact [layout](../../../Rule30/RingReleaseSweepBoard.lean)
start with W₀ = d₀ = 0. For each new index j use

```text
W(j+1) = W(j) + 8 d(j) + 25
d(j+1) = d(j) + 2^W(j+1)
```

At visit k, the old prefix has completed a full number of returns.
The newer records remain isolated by their padding. For j ≤ k the
operand is at ray W(n) − W(j+1) + 12 + 6d(j) and the answer at
ray W(n) − W(j) − 1. Let B = W(n) + 2k + 2. Read all active
operands at tick 2^B − d(k) − 1 and all active answers at tick
2^(B+1) − d(k) − 2. The layout is a proof of existence. Even two
records have total width 268,435,506. The example above is a trace
of the verified recurrence, not a direct simulation of that many ticks.

## Independent registers

A [separate array](../../../Rule30/RingReleaseArrayStore.lean)
supports independent values in m registers and n programmed writes.
Each register j begins with a single raw bit and has a fixed ray.
On write k the register toggles by

```text
(x[j,k] AND y[j,k]) XOR z[j,k].
```

An alternating [guard](../ring_choice/STORE.md) shields each register
from the others. A [one-time change](../../../Rule30/RingReleaseArrayEdit.lean)
to any subset of the actual stored cells after a write reverses exactly
those registers at every later write. The next challenge is to have
the machine itself choose a write using a previously computed address.

```sh
lake build Rule30.RingReleaseSweepEdit Rule30.RingReleaseArrayEdit
```
