# A Y decision that changes every later X checkpoint

Two unbounded registers share the [Quad packet](../quad/README.md).
At each launch, **one physical site reports X zero, then Y zero six
ticks later**. A conditional X credit follows. X may grow or shrink
even while it is arbitrarily large. Both outcomes return to the same
layout in 546 ticks, with the same unread tape. The first launch
and every subsequent one run on ordinary Rule 30.

A separate experiment changes just the X credit enable. At every later
launch the two X values differ by exactly two and Y agrees. On the
final launch this reverses the raw X zero test. The Y zero test at
the same site is unchanged.

## Physical coordinates

Let H and K be the remaining unary counts on the two input tracks.
Let a be the complement of packet cell 78, and b be cell 42. Store
X = H + 2a and Y = K + b. Initial inputs use H = X, K = Y, a = b = 0.
While K is positive b stays zero. The ordinary input encoder just
zips the two unary tracks and installs the common guard. No instruction
trace or comparison outcome is supplied.

Put N = 42(max(X,Y) + 1) + d for the initial guard padding d.
The finite patch occupies 72N + 102 sites starting at −66N. The
left tail alternates and the right tail is blank. At launch i the
clock starts at 546i and the origin is 6N − 252i.

| Tick offset | Site offset | Meaning |
|---:|---:|---|
| 0 | −11 | H positive |
| 0 | −1 | K zero |
| 90 | 53 | X zero |
| 92 | −6 | X zero after removing 2a |
| 96 | 53 | Y zero |
| 201 | −20 | Y zero and a = 0 |
| 201 | −13 | Other input to the next X credit bit |
| 201 | −23 | Next Y unit bit |

The last three taps apply to H positive. The other tests include the
final launch. [Coupled.tests](../../../Rule30/TwoFeedbackCoupledGate.lean)
checks the twelve legal launch types, allowing an arbitrary east
exterior beyond the packet. The moving origin is only used to read
registers and interventions. The detector monitors a fixed 137-site
word at −64 through 72 on every tick.

## Instruction behavior

The [thirteen-label table](../../../Rule30/TwoFeedbackCoupledProgram.lean)
uses ordinary unit increments and conditional decrements. If a = 1
start at `charged` and spend two X units. If a = 0 start at `openX`.
Both paths then execute one conditional X decrement.

* If H was zero, the charged path enters a rejecting loop. The open
  path tests Y and halts exactly when Y is zero.
* If H was positive, execute DECY. On its positive exit keep a and
  on its zero exit complement a and increment Y. Pay two INCX
  instructions exactly when the new a equals one.

[Coupled.transfer](../../../Rule30/TwoFeedbackCoupled.lean) proves the return,
including the shift of both high tracks. [Coupled.cycle](../../../Rule30/TwoFeedbackCoupledCycle.lean)
synchronizes arbitrary repetitions of this four-pass segment after
the initial Y drain. Relative instruction numbers count ordinary
source steps.

| Tick | Instruction | X | Y | Entry |
|---:|---:|---:|---:|---|
| 0 | 0 | n+4 | 0 | openX |
| 546 | 5 | n+5 | 1 | charged |
| 1092 | 11 | n+4 | 0 | charged |
| 1638 | 16 | n+1 | 1 | openX |
| 2184 | 18 | n | 0 | openX |

For example, starting with (6,2) the first cycle begins at tick 1092.
The stationary word occurs at tick 9052. Inverting the credit enable
at tick 201 changes the first returned configuration from (5,1) to
(7,1). At tick 3366 the ordinary X zero bit at site 2717 is one and
the edited X zero bit is zero. At tick 3372 both Y zero bits are one.
The edited orbit stays silent forever.

## Guarantee and limits

[Coupled.simulation](../../../Rule30/TwoFeedbackCoupledSimulation.lean)
implements `Two.Realizes`. Each ordinary instruction takes 1 to 456
ticks. The stationary detector fires exactly at 13N + 4 when Y ≤ X
and X − Y is divisible by four, and stays dark forever otherwise.
[Coupled.intervention](../../../Rule30/TwoFeedbackCoupledPhysical.lean)
gives the terminal X and Y comparison for an edit on any one active
launch. On inputs with Y ≤ X and even X − Y, every such edit
reverses eventual detection.

This is a fixed decidable program. The input's two unary high parts
only decrease. The variable credit is bounded and the live sequence
ends after X active launches. The immediate effect of the edit is
on the temporary credit, and it does not alter the unread high
tracks. Arbitrary reusable growth of high registers remains open.

```sh
lake build Rule30.TwoFeedbackCoupledCycle
python3 -m unittest discover -s tests -p test_two_feedback_coupled.py
python3 -m research two_feedback_coupled 6 2
python3 -m research two_feedback_coupled 6 2 --edit 0
```

The [replay](two_feedback_coupled.py) evolves an uninterrupted light
cone, checks the detector through the permanent pinning bound, and
recovers both initial unary lengths from physical headers. A separate
ordinary instruction interpreter checks the recovered launches.
