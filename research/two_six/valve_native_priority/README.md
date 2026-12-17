# Three physical commands for a two-counter branch

A dedicated first-pass consumer uses the ordinary one-label DECY
[launch](../valve_native/README.md) for a three-way action. After loading,
it reads two adjacent rays at three fixed offsets. The Rule 30 cells
themselves produce **exactly one active command**. No extra bits are
added to the source.

| Time from load | Depth behind right edge | Active command |
| --- | --- | --- |
| 27 | 22 | Decrement Y |
| 51 | 23 | Halt |
| 97 | 23 | Decrement X |

Force just the first command to `b` on the physical row at tick 27
and let Rule 30 continue. The second ray then emits `[X = 0] AND NOT b`
at 51 and `[X > 0] AND NOT b` at 97. This holds for both interventions,
every X and every Y. The original first command equals `[Y > 0]`.
The intervened rows verify causal control of the later two samples.
Only the unmodified trajectory is used for the arithmetic guarantee.

## Instruction and output semantics

The dedicated operation simulates one or two ordinary instructions.

| Label | Instruction | Positive exit | Zero exit |
| --- | --- | --- | --- |
| 0 | DECY | 0 | 1 |
| 1 | DECX | 0 | 2 |
| 2 | HALT | | |

When Y is positive, the operation consumes only label 0. Otherwise it
also executes label 1. The raw halt command is written into the standard
alarm field. The arithmetic sweep appends the full numeral representing
the updated pair. Its mode is division by three, division by two, or
identity. All three signals are ready before the first writer request.
A delay of 97 ticks for that request leaves its actual launch unchanged.

This is a single priority operation on the existing DECY encoding.
The three-label table above describes its semantics. It is not a second
table stored in the source. The moving loader, sensor positioning and
writer are external. The unmodified DECY loop can instead use the
ordinary first command and continue as in [Native](../valve_native/README.md).
Producing another native priority decision on the newly written record
is still open.

## Verification

The Lean namespace is `Rule30.Two.Six.Valve.Native.Priority`.

* [NativePriority](../../../Rule30/TwoSixValveNativePriority.lean) proves the
  physical locations, both single-site interventions, exclusivity and
  the raw command table.
* [NativePriorityStep](../../../Rule30/TwoSixValveNativePriorityStep.lean) defines
  the first-pass consumer and verifies the ordinary instruction fragment.
* [NativePriorityResult](../../../Rule30/TwoSixValveNativePriorityResult.lean)
  proves timing, existence and correctness of the alarm and entire
  output digit string for every initial pair.

```sh
lake build Rule30.TwoSixValveNativePriorityResult
python -m research two_six_valve_native_priority --x 0 --y 1
python -m unittest discover -s tests -p 'test_two_six_valve_native_priority.py'
python -m research two_six_valve_native_priority --finish --max-rays 28
```

The final command is a longer full replay. For X = Y = 0 it loads at
20429, reads back the written alarm at 12035021 and completes the sweep
at 810001357 with digits `(1, 0)` and alarm 1.
