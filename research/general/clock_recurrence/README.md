# Conditional arithmetic without a last stage

Take a program that repeats the following instruction forever. If the
incoming flag is zero evaluate 1 − 1. If the flag is one evaluate
1 + 1. Each new flag is the zero test of that value. One ordinary
Rule 30 run alternates the flags for arbitrarily many operations.
At any boundary, replacing just the flag in a diagnostic copy changes
every later flag.

The initialization has no trial count. The east is blank. The west
is eventually periodic. Both possible inputs use the same material
everywhere except at site zero. The period bound is enormous, so the
replay computes exactly the needed part of the row without enumerating
the period.

| Operation | Tick | Ordinary site | Input 0 | Input 0 with one edit at operation 3 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 |
| 1 | 21,744 | −6,533 | 1 | 1 |
| 2 | 43,488 | −13,066 | 0 | 0 |
| 3 | 65,232 | −19,599 | 1 | 0 |
| 4 | 86,976 | −26,132 | 0 | 1 |
| 5 | 108,720 | −32,665 | 1 | 0 |
| 6 | 130,464 | −39,198 | 0 | 1 |

The general theorem covers any infinite schedule of
[conditional arithmetic stages](../clock_pipeline/README.md) with
nonnegative results on both possible branches of each instruction.
The periodic exterior theorem applies when the schedule eventually
repeats. The initialization of an arbitrary infinite schedule could
itself supply unbounded information.

## What the result excludes

The only computed operand sent into the following stage is one bit.
The new numerical operands come from the program. For a schedule
with period m after k initial stages, the entire row at and west
of the flag, translated to that flag, repeats after 2m further stages
at every boundary from k+m onward. For one repeated instruction it
can only stabilize or alternate. The [proof](../../../Rule30/ClockRecurrenceLimit.lean)
uses the identity `f(f(f(b))) = f(b)` for every function on one bit.

This result leaves open whether the region to the east of the flag
can supply additional useful state. The measured flags move. The
fixed alarm for finite chains is absent here. This repeating
controller alone cannot be a universal machine.

## Initialization and simulation

Use r = site − tick. One step at r uses only r, r+1 and r+2. Denote
the stage width by D and its duration by T. Each stage receives its
bit on ray 0 and writes its result on ray −D after T ticks. The
whole prepared remainder is restored below −D.

1. [Tail](../../../Rule30/ClockRecurrenceTail.lean) proves that the
   inverse preparation of any cell consults only that ray and higher
   rays. Inserting one stage therefore pushes all possible differences
   between two continuations westward by at least D.
2. [Stock](../../../Rule30/ClockRecurrenceStock.lean) defines the
   infinite row one site at a time. A prefix of n stages fixes every
   site back to the negative sum of their widths, inclusive.
3. [Turn](../../../Rule30/ClockRecurrenceTurn.lean) and
   [Run](../../../Rule30/ClockRecurrenceRun.lean) show that the
   remainder and new flag obey the same invariant after each update.
   [Arithmetic](../../../Rule30/ClockRecurrenceArithmetic.lean)
   establishes the signed interpretation and the intervention theorem.
4. [Period](../../../Rule30/ClockRecurrencePeriod.lean) proves an
   eventual spatial period using the [leftward recurrence](../../../Rule30/PacketSpatial.lean).
   For example, a repeated single stage gives a relation between a
   lower ray after T ticks and a ray D positions higher at tick zero.
   The lower initial bit is determined by the next max(2T,D) bits.
   There are only finitely many windows of that size.

## Check the result

```sh
lake build Rule30.ClockRecurrenceLimit
python -m research.general.clock_recurrence.clock_recurrence --count 6
python -m research.general.clock_recurrence.clock_recurrence --count 6 --change 3
CLOCK_RECURRENCE_FULL=1 python -m unittest tests.python.general.test_clock_recurrence
```

The replay requires a C++17 compiler. The observation count selects
a finite slice of a single initial row. Increasing it extends the
slice to the west. In particular, the six-stage slice contains the
three-stage slice unchanged. The simulator advances all ticks of the
slice using the Rule 30 update, with blank eastern continuation.
