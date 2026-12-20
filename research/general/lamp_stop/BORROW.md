# A serial binary decrement in Rule 30

A control bit chooses whether to subtract one from an arbitrarily wide
operand. Every output digit is one raw cell. The last borrow is high
exactly when subtraction was enabled and the operand was zero. This is
a **moving** zero signal at a length-dependent tick. A stationary observer
cannot use it as an all-time alarm without a further construction.

## Reading the wires

At tick t read a pair at sites j−2−t, j−1−t and another at j−t, j+1−t.
Call these input and state. Ordinary Rule 30 updates the state by

```
input (a,b)     state (p,c)
    │               │
    └─────┬─────────┘
          ↓
next state = (a XOR (b OR p), b XOR (p OR c))
```

These two sites are one step to the left on the next row. Their full
light cone lies to the left of j+2. The input pair depends only on the
initial row strictly west of j. The incoming state therefore changes no
operand, even when it changes every digit of the answer.

## Two versions

Both consume the least significant digit first. If q is the current bit
and g the live borrow, let d = q XOR g and c = g AND NOT q. Each line
below gives a single tick. The next line consumes the previous state.

| Version | State before | Input | State after |
| --- | --- | --- | --- |
| Two ticks | (g,0) or (g,g) | (0,q) | (q OR g,d) |
| | (q OR g,d) | (q,q) | (c,c) |
| Three ticks | (0,g) | (q,q) | (0,d) |
| | (0,d) | (0,q) | (q,g) |
| | (q,g) | (q,q) | (0,c) |

Each version writes d at tick si+1, site j−si for slot i and stride s.
At tick sn the final borrow is at j−sn or j+1−sn respectively. The
[same arithmetic theorem](../../../Rule30/LampStopBorrowArithmetic.lean)
covers leading zeros, empty words and wraparound. In little-endian order,
the example `000101` represents 40 and becomes `111001`, representing 39.

The [three-tick version](../../../Rule30/LampStopBorrowSingle.lean)
has an extra property. After any prefix u, the actual current row is a
[fresh installation](../../../Rule30/LampStopBorrowCut.lean) of the
remaining bits, including the newly computed control. This equality
holds site for site on the remaining strip. No refitting or diagnostic
changes occur during an ordinary run.

To test causal dependence, [one-site comparisons](../../../Rule30/LampStopBorrowLive.lean)
change just the state cell at a boundary. The suffix then executes with
the replacement borrow. Changing the raw difference instead, one tick
later, changes the reread of g. For a zero digit, it changes the next
borrow too. Both comparisons leave every future input pair intact.

## What is fitted

The [installer](../../../Rule30/LampStopBorrowBoard.lean) uses the
[inverse diagonal map](../../../Rule30/PacketRay.lean) on the prescribed
input pairs only. An n-bit operand costs 4n or 6n western sites plus
two initial state sites. All exterior cells are arbitrary. Holding the
strip fixed, toggling just one state site selects pass or decrement.
The two circuits process one word each. Chaining decrements on the same
computed word requires a compatible input to the next circuit.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.borrow 000101
python3 -m research.general.lamp_stop.borrow 000101 --flip 4
python3 -m research.general.lamp_stop.borrow 000101 --stride 2
python3 -m unittest tests.python.general.test_lamp_stop_borrow
lake build Rule30.LampStopBorrowLive
```

The [replay](borrow.py) prints the initial row and raw pairs.
`--flip 4` complements the difference cell on tick four after sampling it.
The long test compares all 2,816 output digits with a borrow crossing
2,047 zeros on the native runner.
