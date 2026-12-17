# Detecting arithmetic returns at every tick

`Rule30.DoubleTapeThreeSignal` proves a fixed, contiguous alarm for
any bounded-duration mixture of [trit and arithmetic instructions](../three_cycle/README.md).
The operand, countdown, device and dispatch table can change each time.
The same alarm works across all programs satisfying the chosen bound.
It recognizes trit zero at instruction boundaries and nowhere else.

## The delimiter

Choose m with 807 + T ≤ 1212m for every instruction duration T.
Place key 1, then 3m copies of key 0, then key 1 before each payload.
These commands are a reversal, m full rotations and another reversal.
Their composition is the identity on every trit. The payload still
executes its ordinary physical trace. The overhead is 404(3m + 2) ticks.

The detector reads the lower tape for the first 3m + 1 keys and then the
two cells of mode 0. Its width is W = 404(3m + 1) + 2 and it covers
sites −W through −1. For T = 7153, m = 7 gives W = 8890 and an
instruction interval of 16445 ticks.

Why does this work during a long subtraction? Every match forces a valid
initial state and enough tape to execute a known key prefix. During its
first 1212m ticks, including the endpoint, the only possible occurrence
of key 1 is the initial tick. This follows from the
[all-tick key clock](../three_sync/README.md) and the Rule 30 light cone.
The same spacing bound holds at each genuine delimiter, for any trit.
The distance between consecutive delimiters is at most 2424m + 1.
Every interior tick is within 1212m ticks of one endpoint. A candidate
on the first side contradicts the true delimiter's forced prefix. A
candidate on the other side forces a prefix that rules out the next
real delimiter. The proof needs no enumeration of arithmetic trajectories.

## Results and scope

All names are under `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe`.

* `Here.exact` proves the two-endpoint argument for any intervening
  Rule 30 evolution of the permitted duration.
* `arithmetic` identifies the actual command, subtraction, written
  packet and returned trit after the transparent guard.
* `exact_time` and `Patch.finite` characterize every alarm tick on
  infinite streams and finite patches. A finite patch needs the cells
  from −W minus the observation horizon through site 39. All exterior
  cells are arbitrary.
* `simulation` and `correct` use the repository simulation interface.
  The source state consists of a program position and a trit. Instruction
  durations may differ. `periodic` gives ultimately periodic input when
  the supplied instruction stream is ultimately periodic.

The controller receives a read-only sequence of instructions and fresh
operands. This construction addresses detection during arithmetic.
It leaves the problem of autonomously maintaining two unbounded mutable
quantities.

## Replay

```python
from research.double_tape.three_cycle.double_tape_three_cycle import Debit
from research.double_tape.three_signal.double_tape_three_signal import patch

x = patch([Debit(47, 0, 1), 0], 2, m=7)
assert x.ticks == (0, 16445, 26141)
assert x.hits() == [26141]
```

`patch` needs no intermediate values. `hits` compares the entire
detector against a single physical cone on each tick. The longer test
also checks the raw digit and packet observations independently.

```sh
lake build Rule30.DoubleTapeThreeSignal
python3 -m unittest discover -s tests -p test_double_tape_three_signal.py -v
```
