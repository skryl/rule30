# A written bit controls the next return

Two literal input cells feed a NAND gate. The gate affects a write,
the moving controller resets, and the written bit selects whether
the **next** reset succeeds. This happens on one Rule 30 orbit. The
calculation works with an arbitrary finite suffix. With the suffix
blank, a stationary comparison reports exactly for the input that
writes one.

## The experiment

Run `python3 -m research motor_loop --diagnostics`. The first four launches
have no interventions. The last two each change one cell once.

| Initial sites 111, 112 | NAND at 108 and 109, tick 11 | Written at 113, tick 22 | Reset at tick 44 | First report with blank suffix |
|---|---:|---:|---|---|
| 00 | 1 | 0 | Yes | Never |
| 01 | 1 | 0 | Yes | Never |
| 10 | 1 | 1 | No | 351 |
| 11 | 0 | 0 | Yes | Never |

All four rows reset at tick 22. At that point every controller cell
is back in its initial state, two sites farther right. The new memory
begins at 113. Its first bit is A AND NAND(A,B), equivalently A AND
NOT B. The remaining cells continue to encode the entire old word.

In the 10 case, toggling **only site 109 at tick 11** leaves the
first reset intact, changes the written bit to zero and restores the
second reset. A separate edit at **site 113 at tick 22** reverses
the second reset decision for all four inputs. For 10, toggling
site 113 after the earlier edit reverses the decision again. These
are causal tests. Neither change is used by the autonomous program.

The stationary observer compares sites −137 and 0 at every tick.
For the blank suffix both single edits suppress the positive report
forever. [Lean proves the three ordinary negative cases and the two
diagnostics](../../../Rule30/MotorLoopAlarm.lean) by entry into an invariant
class. A [direct spacetime calculation](../../../Rule30/MotorLoopFirst.lean)
checks the first positive tick. A failed reset by itself need not
produce a report on other inputs.

## The general loop

Use the [moving reader](../../quick_library/steer_word/README.md) at site 19.
Place a fixed 62-bit word C immediately after its 30-cell head, then
a finite payload x in increasing order of significance. The left
background has period 137 and the right side is blank.

```text
C       = 0x3810bfc4e70fdffc
load(x) = C + 2^62 x
G(w)    = w XOR ((w >> 1) OR (w >> 2))
F(w)    = G^11(681 + 2^10 w)
```

Here the superscript on G denotes iteration. The row advances through
two passes, each eleven ticks long. Read bits 54 through 61 of
F(load(x)) as a byte, low bit first. The frame returns precisely on
05 or 35 in hexadecimal. Either success produces the same general
form with the following new payload.

```text
Y(x) = G^22((C >> 42) + 2^20 x)
```

[The whole-row theorem](../../../Rule30/MotorLoop.lean) applies to every
number of consecutive successes. After k of them the head is at
19 + 2k and memory is the k-fold iterate of Y. The comparison was
silent throughout. A nonzero payload grows by 20 cells per return.
An external inverse recovers every previous payload from the new one.
Nothing runs that inverse inside the cellular automaton.

[One example](../../../Rule30/MotorLoopExample.lean) begins with x equal to
0x4af0. Its first 23 attempts succeed, including byte 05 on attempts
2 and 8. At tick 506 the complete controller is ready again, this
time at site 65. The 24th attempt loses the frame. This is a finite
instance of the general conditional invariant.

## Why the classification is exact

A direct two-pass cone has 24 free bits. Split the check at tick 11.
[The first check](../../../Rule30/MotorLoopCode.lean) retains a few extra cells
after the byte where needed. [The second](../../../Rule30/MotorLoopReturn.lean)
checks every extension of each retained pattern.

| Byte at tick 11 | Additional low bits of the rest of the word | Reset |
|---|---|---|
| 05 | Low 3 have value 3 | Yes |
| 35 | None needed | Yes |
| 5d, 65, 9d | None needed | No |
| 85 | Low bit is 1 | No |
| b5 | Low 5 have value 6 or 28 | No |

This covers all suffixes with at most 17 free bits in the first
check and 12 in the second. The Lean kernel evaluates the packed
checks. The [Python tests](../../../tests/python/motor/test_motor_loop.py) also replay
whole words with the native Rule 30 runner.

For the gate use x = 0x715a24 + A + 2B + 2^36 u. The two input
cells vary independently. Any natural u works for the [write
logic](../../../Rule30/MotorLoopWrite.lean) and [second reset](../../../Rule30/MotorLoopCausal.lean).
The report table takes u = 0.

## Remaining step

The loop preserves information and uses a new memory bit to control
a later physical action. The example does not yet give a repeatable
instruction for accessing arbitrary old records. In particular,
the calculation of A AND NOT B is established for one input layout.
The invariant for later passes describes the exact growing word,
but gives no continuing interpretation as independently accessible
operands or a universal machine.
