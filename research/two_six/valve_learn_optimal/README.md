# How much state does one return detector need?

The [occurrence clock](../valve_learn/README.md) for a width-`w` prefix uses
one live Rule 30 ray and exactly `w` private bits, including the anchor.
The clock can be restarted at any tick. This memory cost is sharp even
if only the first positive return must be recognized.

## Model

Fix a trajectory and a start threshold `B`. A deterministic observer
initializes its private state at the chosen tick `a ≥ B`. An update
gets the absolute tick and private state, and returns the next state and
an output bit. The update can depend arbitrarily on the shared trajectory,
including its future. Only private state can communicate the restart to
later updates. The first positive output must occur at `a + P`, for
`P = 2^w`. Later outputs are irrelevant for the lower bound.

At the common tick `B + P − 1`, consider restarts at `B + i` for
`0 ≤ i < P`. Their next pulses are due in `i + 1` ticks. Two equal states
would produce identical future outputs, contradicting the earlier of
the two deadlines. Thus all `P` states are distinct. Even variable-length
binary strings of length below `w` supply only `P − 1` possibilities.

## Consequences for local hardware

With a fixed `w` bits all patterns occur at that same tick. Exactly one
causes a positive output on the next update. Any test that certifies a
positive answer must read every private bit, even if later addresses
depend on earlier reads. Flipping a missed bit gives a reachable state
that must remain silent. In particular a radius-`r` observation of
one private bit per site requires `w ≤ 2r + 1`. The site assignments may
vary with time and copies of bits are allowed.

If every later return is also required, label each state by its restart
index `i` at each tick. The transition sends `i` to `i − 1` modulo `P`
in the next labeling and emits exactly at `i = 0`. These labels need
not be constant over time. The occurrence clock attains the bound on
every calibrated trajectory, including width zero.

This concerns an observer of one fixed trajectory with arbitrary private
restart times. It places no such restriction on special launch schedules,
devices that change the trajectory on restart, or an observer allowed
extra storage. It does not bound total two-counter simulator memory.

## Lean certificates

All names below are in `Rule30.Two.Six.Valve.Learn.Lower`.

| File | Theorems |
| --- | --- |
| [LearnLower](../../../Rule30/TwoSixValveLearnLower.lean) | `distinct`, `minimum`, `bits` |
| [LearnOptimal](../../../Rule30/TwoSixValveLearnOptimal.lean) | `optimal` for each calibrated board |
| [LearnStates](../../../Rule30/TwoSixValveLearnStates.lean) | `variable_width`, `full` |
| [LearnPermutation](../../../Rule30/TwoSixValveLearnPermutation.lean) | `reset`, `shift`, `physical_shift` |
| [LearnLocal](../../../Rule30/TwoSixValveLearnLocal.lean) | `unique`, `all_bits`, `probes`, `radius` |

Build all five with `lake build Rule30.TwoSixValveLearnLocal`.
