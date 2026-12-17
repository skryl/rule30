# Two-counter machines with recurring register operations

Fix a nonempty cycle of L register operations. Each phase has two
live labels, 0 and 1. A line specifies INC X, INC Y, DECJZ X or
DECJZ Y. Each live label has its own next label for each possible
outcome. An exit can choose either live label at the next phase
or halt. Both registers are arbitrary natural numbers. The source
is an ordinary finite [two-counter machine](../../../Rule30/TwoMachine.lean).

[Schedule.sim](../../../Rule30/DoubleTapeThreeScheduleRun.lean) proves
`Two.Realizes` with one common 427-site detector beginning at −407.
Every instruction before the first halt takes 3232 ticks. The two
physical state sites at −2 and 7 identify the live label or halt.
The first detector hit is at exactly 3232 times the first halted
instruction index. A nonhalting program is silent forever.

## Example

Use the following two alternating phases. Each pair lists the exits
for incoming labels 0 and 1. A 2 means halt.

| Operation | Positive | Zero |
| --- | --- | --- |
| DECJZ X | (0,0) | (1,1) |
| DECJZ Y | (0,2) | (0,0) |

X zero arms the Y test. Starting at label 0, the program halts
exactly for X < Y. On input 0,1 the two transitions are 0 → 1 → 2,
so the first hit is at 6464. On 1,0, a zero Y disarms the test
on every subsequent pass and the detector stays silent.

## Why there is an effective finite installation

Each counter has a schedule of increments, saturated decrements and
holds. Its zero flags can be prepared independently of the other
counter and of the live label. The tape contains both possible live
exits at every step. The trit on the orbit selects which one applies.
The initial label changes no tape cells.

For one counter let v(i) be its value just before step i. Comparing
two trajectories one full cycle apart preserves their order on every
step. If v(L) ≥ v(0), all zero observations repeat from step L onward.
Indeed, a zero at step i ≥ L implies a zero one cycle earlier. From
that match onward both trajectories agree. If v(L) < v(0), restart
the argument with a strictly smaller counter. This proves periodic
zero observations after at most v(0)+1 cycles, even with unlimited
counter growth. See [Ordered.bounded](../../../Rule30/DoubleTapeThreeStable.lean).

After max(X,Y)+1 cycles both streams repeat. Two more cycles suffice.
If still active, the trit must have repeated at two of those three
boundaries. Its whole future then repeats. The [first-halt bound](../../../Rule30/DoubleTapeThreeScheduleBound.lean)
is therefore B = L × (max(X,Y)+3). The [finite encoder](../three_end/README.md)
loads exactly B maps on fixed periodic tails, using 4239 + 33128B
sites. No external clock or stopping rule is needed for detection.
After a halt the maps preserve state 2 through B, then reports cease.

The operation and register in each phase are fixed by the schedule.
Their flag streams are computed at installation. The control state
selects the next label, and cannot select a different register update
in this construction. This restriction is what makes the finite
bound possible. Arbitrary two-counter tables remain open.

```sh
lake build Rule30.DoubleTapeThreeScheduleRun
python -m unittest tests.python.double_tape.test_double_tape_three_schedule
python -m research double_tape_three_schedule 0 1
python -m research double_tape_three_schedule 1 0
```
