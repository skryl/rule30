# A new write on every pass controls the eventual return

The [steering word](../../quick_library/steer_word/README.md) has a physical
stop test. Watch site zero on every ordinary tick and look for
`10?????????0` in time order. Every question mark accepts either bit.
A match means the growing word has made the head turn back.

Here is a further property of **every run that returns**. Each completed
eleven-tick pass before the turn writes a control bit. Restoring that one
cell to its value one or two ticks earlier on a separate copy has three
consequences.

1. The corresponding control bit on **every later pass up to the turn**
   differs from its original value. All these effects follow from the
   same single change.
2. The physical turn decision becomes zero.
3. The stationary clock at site zero stays intact forever, including the
   entire history across the comparison time. The stop signal never occurs.

The actual orbit uses no edits. The comparisons identify a necessary
part of the computation. In the [earlier recurring register](../lamp_spine/README.md)
separate consecutive comparisons need not imply persistent influence.
Here a single comparison reaches every subsequent link.

## Two unedited runs

Both rows have the same period-137 left background and blank right
tail. Start the head at site 19 and load the [example word](../../../Rule30/LampStopExample.lean)
at site 49, low bit first. Only the input at site 246 differs.

| Site 246 | Tick 484, site 89 | Outcome | First completed signal at site zero |
| --- | --- | --- | --- |
| 0 | 1 | Turn after 43 rewrites | 768 |
| 1 | 0 | Lock into eastward travel after 44 rewrites | Never |

Lean proves both decisions, eventual detection in the first case and
permanent silence in the second. The exact positive date comes from
replay. The replay also checks the complete words and all 43 independent
one-cell comparisons on the positive input.

At tick 10 site 51 changes to zero. It is still zero at tick 11 when
the first pass hands it on. At tick 22 the same physical site changes
back to one. Restoring the old one at tick 11 suppresses that later
one, all subsequent selected writes and the turn. Restoring the old
zero at tick 22 alone also suppresses the turn.

## The physical gate

Let j be the head site at the start of a pass that continues east.
Nine ticks later read A, B and C at sites j+32 through j+34. The
[next two ticks](../../../Rule30/LampStopGate.lean) yield this pair at
j+31 and j+32, the low cells of the next word.

```text
L = NOT (A OR B)
R = L OR (A XOR (B OR C))
```

The pair 01 in spatial order gives the [permanent eastward mode](../../../Rule30/LampStopLock.lean).
It cannot occur on a returning run. Pair 11 has just changed its
first cell from zero. For 00 the second cell changed from one to zero
a tick earlier. In either case restoring the changed cell produces 01.
Any later intact pair 00 or 11 differs from 01 at exactly its own
selected cell. This is the [persistent effect](../../../Rule30/LampStopPath.lean)
on the remaining passes, including the last pass before the turn.

The theorem has no chosen time limit. It does not establish that
arbitrarily long returning paths exist. The 43 rewrites are one finite
witness. Repeated writes and a physical stop detector leave the
programmability of this growing word open.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.lamp_stop --path
python3 -m unittest tests.python.general.test_lamp_stop
lake build Rule30.LampStopExample
```
