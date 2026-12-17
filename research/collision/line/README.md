# One unary input to a repeating halt alarm

The [719-label interpreter](../../double_relay/bobbin_universal/README.md) takes
an arbitrary source program and configuration as one natural number
N. Its second counter starts at zero. For any chosen horizon k in
**interpreter instructions**, one layout works for all N.

If the interpreter halts by k, `00101011` appears at sites −6 through
1 and repeats every 17 ticks forever. Otherwise it never appears.
[Interpreter.exact](../../../Rule30/CollisionLineInterpreter.lean) covers
every tick. The finite layout before loading N takes at most

* 2k + 5 command packets,
* 432k + 1,101 ticks to the first positive alarm,
* 62,428k + 159,406 sites between fixed periodic tails.

These are physical costs. Planning computes a table of bounded
outcomes by exploring symbolic paths for all possible N. Rule 30
selects the matching outcome. The bounded table depends on k.
[Interpreter.family](../../../Rule30/CollisionLineInterpreter.lean) proves
that the source halts exactly when **some** k gives an alarm.
`Interpreter.eight` gives the corresponding result for the compiled
eight-phase tag program. Both existential choices are outside the
physical run. A single row that handles an unknown halting time
remains an open problem.

## One use of each unary threshold

With Y initially zero, the [range planner](../tree/README.md)
has one unknown amount. Its leaves ordered by decreasing X have
this [proved shape](../../../Rule30/CollisionLine.lean) for some d ≤ k.

    X ≥ d,  X = d−1,  X = d−2,  …,  X = 0

Each leaf asks just its lower bound. The first true answer identifies
the leaf. [One copy](../../../Rule30/CollisionLineSingle.lean) of each unary
bit through d suffices. Increasing X by one below d changes exactly
one 326-site command from B to M. These commands differ at 36 raw
sites. Higher values have identical layouts. Even the astronomical
packed N can be capped at k without changing any cell of the row.

| Pair | Starting in 0 | Starting in 1 | Starting in 2 |
| --- | ---: | ---: | ---: |
| BB | 0 | 1 | 2 |
| BM | 1 | 1 | 2 |
| MB | 2 | 1 | 2 |

A low threshold emits BB. A high emits BM for a halting leaf or MB
for a live one. After the first high every later pair preserves
the saved answer. [Select](../../../Rule30/CollisionLineSelect.lean) verifies
this lookup against the two-counter semantics. A fixed ABA suffix
changes 2 to 0 and leaves 1 intact. The [receiver](../../general/trit_latch/README.md)
starts repeating on 1. All inputs share the same western receiver.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research collision_line 2 1 --full
python3 -m research collision_line 2 2 --full
python3 -m research collision_line 8 7 --interpreter
COLLISION_LINE_FULL=1 python3 -m unittest discover -s tests -p test_collision_line.py
lake build Rule30.CollisionLineInterpreter
```

The default program halts exactly when X = 1. Both two-step examples
use nine packets in a 284,262-site patch. For X = 1 the first alarms
are at 1,965, 1,982 and 1,999. For X = 2 the detector stays silent.
The third command starts the actual interpreter at label 3 on the
literal amount 7. This exercises only the first eight instructions.

The replay verifies all trits and checks each tick through five
repetitions. By default it builds the observed light cone. Use
`--full` to prepare the entire patch. The all-time result is in Lean.
