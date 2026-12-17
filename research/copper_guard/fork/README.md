# A generated bit can dispatch an arbitrary cyclic tag program

Take any cyclic tag program p and any finite binary input w.
The compiler builds one new program from p alone. For each w two
initial words reach the same physical appointment after all literal
input cells have been consumed. On one branch there has already
been an additional complete read and copy of the data.

At contact, the **entire Rule 30 rows differ on one cell**. Its
generated value selects one of two outcomes.

* **Zero** drains the encoded payload and triggers a stationary
  `01` at sites 0 and 1. For nonempty w the first report occurs
  from 0 to 128 ordinary ticks after first empty.
* **One** shifts the payload by one phase and runs p on w. The
  same stationary detector stays silent forever.

The high branch includes every cyclic tag computation. Its moving
parse recognizes later empty queues, but the fixed detector misses
them. For example, the one-zero tape empties after one simulated
step for every p, with no stationary report. This is a proved
limitation of the current receiver.

## Why the data survive the fork

Let N be twelve times the number of source rules. Each bit d
initially occupies a block of N cells with a single one at offset
6+d. A stored record uses offset 4+d instead. The final encoding
E(d) is d followed by eleven zeros.

The compiled program uses the following phases, counted from zero.
All remaining appendants are empty.

| Phase | Appendant |
|---|---|
| 0 | `11` |
| 2 | `01` |
| 3 | `0` |
| 7, 8 | Stored record for 0 or 1 |
| 9, 10 | E(0) or E(1) |
| 6+12j | E applied to source rule j |

Both requests start with a one followed by the literal blocks of
w. Write R for the concatenated stored records and g for `2+|R|`.
The high request also has a one and g−1 zeros at the end.

The first scan writes `11 R`. During the next g commands the high
branch consumes its extra input without writing. The low branch
consumes `11 R`, changes the heading to `01` and copies each record,
including every zero. At command `k = 2g−1` the two generated
tapes are therefore `01 R` and `11 R`.

The next scan converts R into E(w). Only the high heading writes
a leading zero. The low execution starts E(w) in phase 5 and every
data bit encounters an empty rule. The high execution consumes the
extra zero and starts E(w) in phase 6. Each active data bit now
encounters the corresponding encoded source appendant. The eleven
padding zeros take it to the next source phase, without changing
the remaining data.

## What is physical

The Binary age of the high request exceeds that of the low request
by `2^(k+1)`. At command k the two generated ages have exactly
the same difference. Subtracting initial ages gives one elapsed
time. A common calibration sets the head polarity and a Copper
mount connects the raw tap to the receiver.

The two inputs use the same patch boundaries, absolute sender site
and tick. These choices depend on p and w. The inverse preparation
of lower cells can differ between branches. Flipping only the head
at the meeting exchanges the full subsequent orbits. This flip is
diagnostic. Neither ordinary execution needs an intervention.

The [block theorem](../../../Rule30/CopperGuardForkBlock.lean) quantifies
over every live source step and **all twelve** of its compiled
commands. Each has a physical moving-row parse, a unique positive
Move duration and a next State. The actual row is the ordinary
Rule 30 evolution of the encoded input, with a fixed translation
and the usual moving frame. The proofs of that parse do not turn
the moving observer into a stationary detector.

## Exact scope

The compiled source empties if and only if the branch is low or
the supplied computation empties. The fixed detector fires if and
only if the branch is low. It is sound for all inputs. Its full
simulation invariant applies to the low branch and to the high
branch when the continuation runs forever. A later halt still
needs a new physical signal.

| Modules | Results |
|---|---|
| [Fork](../../../Rule30/CopperGuardFork.lean), [Read](../../../Rule30/CopperGuardForkRead.lean), [Step](../../../Rule30/CopperGuardForkStep.lean), [Source](../../../Rule30/CopperGuardForkSource.lean) | Compilation, copy pass, phase shift, arbitrary simulation and halting relation |
| [Time](../../../Rule30/CopperGuardForkTime.lean), [Socket](../../../Rule30/CopperGuardForkSocket.lean), [Moving](../../../Rule30/CopperGuardForkMoving.lean) | Synchronized ages, general scheduled contact, loaded physical clock and parse rejection |
| [Alarm](../../../Rule30/CopperGuardForkAlarm.lean), [Encoding](../../../Rule30/CopperGuardForkEncoding.lean), [Mount](../../../Rule30/CopperGuardForkMount.lean), [Latency](../../../Rule30/CopperGuardForkLatency.lean) | Stationary report, fixed exteriors, whole-row switch and bounded low latency |
| [Runtime](../../../Rule30/CopperGuardForkRuntime.lean), [Result](../../../Rule30/CopperGuardForkResult.lean), [Block](../../../Rule30/CopperGuardForkBlock.lean) | Physical states, loss of Move on later empty, all-time silence and sharp counterexample |

## Independent replay

```sh
lake build Rule30.CopperGuardForkBlock
python3 -m unittest discover -s tests -p 'test_copper_guard_fork.py'
c++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/bank
python3 -m research copper_guard_fork --native /tmp/bank
```

The source replay covers 1,680 cases with one or two rules,
appendants up to length two, tapes up to length three and both
flags. It checks up to twelve source steps per case. A separate
growing example checks 512 steps.

For the smallest one-rule empty-tape program the native replay
advances the retained moving suffix through 137,438,953,472
ordinary ticks, a full period at the selected ray −48. After
checking every half-period flip it reduces the target time
476,741,369,856 modulo that period. An independent AVX-512 orbit
check covers the first 2,048 ticks. A separate two-link receiver
cone starts 96 ticks before contact and reverses the first report
at offset 330 under a single-cell flip. The general execution and
the full stationary receiver are proved in Lean.
