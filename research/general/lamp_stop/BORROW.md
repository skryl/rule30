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

## A mixed instruction stream

The three-tick format supports arbitrary finite sequences of two
[instruction types](../../../Rule30/LampStopBorrowScript.lean). All
instructions use the same two-cell state (0,g).

* `Sub(w)` writes the digits of w−g and hands the final borrow to the
  next instruction. Its duration is three ticks per bit.
* `Op(k,q)` takes the live state bit and a fresh literal q, then hands
  their Boolean result to the next instruction after seven ticks. The
  output is truth-table bit g+2q of k. The source provides k and q
  before the computation. The state g is generated on the board.

The [14-site gates](../../../Rule30/LampStopBorrowCommand.lean) were
selected so replacing q does not disturb any later instruction. At
the start of a gate, with the state at j,j+1, the literal is at j−3.
The two XOR-family gates use one extra copy at j−6. The two projections
that ignore q have four copies spanning j−6 through j−3. The
[seam proof](../../../Rule30/LampStopBorrowPlate.lean) checks that
these changes disappear completely to the west of the next state.

| k | Function of g and q | k | Function of g and q |
| --- | --- | --- | --- |
| 0 | false | 8 | g AND q |
| 1 | g NOR q | 9 | g equals q |
| 2 | g AND NOT q | 10 | g |
| 3 | NOT q | 11 | g OR NOT q |
| 4 | NOT g AND q | 12 | q |
| 5 | NOT g | 13 | NOT g OR q |
| 6 | g XOR q | 14 | g OR q |
| 7 | g NAND q | 15 | true |

For example, with g initially high, `Sub(A), Op(7,1), Sub(B)` decrements
B only if A was nonzero. A zero A underflows and the NAND gate clears
the control bit. Either changing that generated borrow, or changing the
single NAND literal to zero, re-enables the decrement. The
[intervention proof](../../../Rule30/LampStopBorrowScriptLive.lean)
carries the changed control into any remaining instructions.

## A remote start

The [delayed version](../../../Rule30/LampStopBorrowSignal.lean)
receives g from a [physical wake](../../../Rule30/GridRevisitPhaseForkWakeSubtractRoute.lean).
A single request site launches it. Given total program duration T,
the western patch is shared by both control values and all start
indices k = a + 2^(2T) m for fixed a and arbitrary m. Contact occurs
at tick 55,332 + 36,720 k, site −57,928 plus the contact tick.
That is an unbounded family of admissible delays. The gap between
successive admissible indices grows exponentially with program length.

```sh
python3 -m research.general.lamp_stop.borrow_script 000 7:1 00001 --delay 0
python3 -m research.general.lamp_stop.borrow_script 000 7:1 00001 --delay 0 --flip-literal 1
python3 -m unittest tests.python.general.test_lamp_stop_borrow_script
lake build Rule30.LampStopBorrowSignal
```

The first program produces little-endian `111` and `00001`. Changing
the literal on job 1 after arrival produces `111` and `11110`.
The [replay](borrow_script.py) samples raw cells, including both state
bits at every instruction boundary. The tests also execute a script
of 200 jobs with all opcodes.

These programs have one live bit across records. Each operation
receives a fresh stored operand. They do not feed the entire newly
written number back as the operand of an arbitrary next instruction.
The observer still needs the position and time of the final bit.
