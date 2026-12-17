# Returning six-bit gate with a single exit word

On each of the two [matched autonomous starts](../harbor_twin/README.md),
a fixed Rule 30 gate makes **more than 800 successful returns** before
its first exit. Its entire western half-line resets every 20 ticks.
The evolving cells on its east supply a new six-bit operand each time.

One cell at site **44** reports the exit. Read that cell every tick
starting at tick zero. Its first **0101000**, in time order, marks
the first failed return. An observer needs neither a clock nor a count
of the returns. This is an intermediate event. Both final outcomes of
the [Harbor detector](../harbor/README.md) follow such events.

## Local rule

Use the period-155 western background `Decade.ground 0` through site 0
and place `0x3341f35fb173` in sites 1–47, least significant bit first.
Sites 48 onward can be arbitrary. At time `20k` let q be the six-bit
word occupying sites 48–53, also least significant bit first.

| q | First change at site 47 from the successful trace |
| --- | --- |
| 2, 6, 10, 26, 38, 42, 58 | None. Sites through 47 return after 20 ticks. |
| Odd | Tick 1 |
| 8, 16, 24, 40, 48, 56 | Tick 5 |
| 14, 22, 30, 46, 54, 62 | Tick 7 |
| Remaining values | Tick 8 |

The trace at site 47 in a successful trial is the low-bit-first reading
of `0xff32e` over 20 ticks. On runs with site 48 initially low, the
first deviation ends the first occurrence at site 47 of one of the
three words **11100**, **10101**, **01000**. This covers even a failed
first trial.

The rule becomes simpler after **one successful trial**. On each
success the next operand either succeeds or belongs to the restricted
set **1, 25, 33, 34, 57**. A 42 even guarantees that the following
trial succeeds. These are necessary bounds on successors. They do not
assert that every allowed sequence can actually be generated.

For any initial operand in the success set or the restricted failure
set, the first **0101000** at site 44 ends at tick

* `20k + 20` if the first failed trial has q = 34,
* `20k + 8` on every other first failure.

There is no occurrence at any time if all trials succeed. The proof
checks overlaps across every trial boundary. All the local claims hold
for arbitrary further eastern data. No bit is inserted or reset during
evolution.

## Timing on the moving program

The [two inputs](../harbor_twin/README.md) start with the same
station. The fifth moving return produces C = B at site 2,619. The
last two rows are separate diagnostic interventions changing just that
cell at tick 2,560. The table gives dates from the original start.

| B | Fifth C | Operation | Successful returns | Exit q | First at 47 | First at 44 | First 00 at 1 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | None | 819 | 33 | 16,381 | 16,388 | Never |
| 1 | 1 | None | 814 | 33 | 16,281 | 16,288 | 16,566 |
| 0 | 1 | Flip | 823 | 34 | 16,468 | 16,480 | 17,206 |
| 1 | 0 | Flip | 902 | 33 | 18,041 | 18,048 | Never |

Even the same exit operand 33 can precede either final decision.
The eastern context still matters. A route to universality would need
to connect the gate to an arbitrarily long computation while proving
that only a genuine halt can force an exit. These finite examples do
not establish such a connection or the existence of an infinite
sequence of successes.

## Verification

The namespace is `Rule30.Copper.GuardHarbor.Port`.

* [Station](../../../Rule30/CopperGuardHarborPort.lean) and
  [gate](../../../Rule30/CopperGuardHarborPortGate.lean) prove the western
  half-line invariant and all 64 operand cases.
* [Window](../../../Rule30/CopperGuardHarborPortWindow.lean) and
  [result](../../../Rule30/CopperGuardHarborPortResult.lean) prove exact first
  detection at site 47 and the infinite silence equivalence.
* [Successors](../../../Rule30/CopperGuardHarborPortFollow.lean) bounds the
  next operand by pulling masks back over the full 20 ticks.
* [Single](../../../Rule30/CopperGuardHarborPortSingle.lean),
  [failure traces](../../../Rule30/CopperGuardHarborPortSingleData.lean),
  [alarm](../../../Rule30/CopperGuardHarborPortSingleAlarm.lean) and
  [equivalence](../../../Rule30/CopperGuardHarborPortSingleResult.lean) prove
  the site 44 result.
* [Checker](../../../Rule30/CopperGuardHarborPortCheck.lean),
  [site 47](../../../Rule30/CopperGuardHarborPortTwin.lean) and
  [site 44](../../../Rule30/CopperGuardHarborPortSingleTwin.lean) verify the
  contact counts and first markers on the two inputs and on the two
  diagnostic continuations. In the Lean statements for the continuations,
  time starts at the split, after 128 successful returns. The independent
  replay scans every tick from the original start, including overlaps
  across the split. Exit operands in the table come from that replay.

```sh
lake build Rule30.CopperGuardHarborPortSingleTwin
python3 -m research copper_guard_harbor_port
python3 -m unittest discover -s tests -p test_copper_guard_harbor_port.py
```
