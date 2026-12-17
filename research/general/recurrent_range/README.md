# One bit controls a register 6,331 cells away

On a single Rule 30 row, write the mode A at site 15,227 and the data
B at site 21,558. All other cells, both exterior periods and the start
time are the same for all four inputs. The data register either
alternates forever or settles high, according to A.

| A | B | Data read at the first six visits |
| --- | --- | --- |
| 0 | 0 | 0 1 0 1 0 1 |
| 0 | 1 | 1 0 1 0 1 0 |
| 1 | 0 | 1 1 1 1 1 1 |
| 1 | 1 | 1 1 1 1 1 1 |

Visit n is at tick 30,368 + 208n. Read A at 1,211 − 96n and the
data at 7,542 − 96n. The **distance at any one visit** is 6,331.
Both addresses move west. The separation between the initial mode
and the first data reading is 7,685 sites west.

The [input theorem](../../../Rule30/RecurrentRangeStart.lean) proves
the whole table for every n. Its [recurrent state](../../../Rule30/RecurrentRangeCycle.lean)
also carries the [two-register circuit](../recurrent/README.md) on
the same row. Only three states of the new register persist. The
high mode loses the initial data.

## Which cells do the work?

After the first visit, if D is the observed data, the next read is
**A OR (NOT D)**. A recurrence alone could just be a description of
a clock. Two [single-cell tests](../../../Rule30/RecurrentRangeControl.lean)
check actual dependence on the generated bits.

* Flip D at any visit on a comparison row. With A = 0, **every**
  subsequent reading is reversed, starting on the next visit. With
  A = 1, all subsequent data readings remain high. In either case a
  complete canonical state has returned within two visits.
* Flip A at any visit. Within 146 visits the new mode has taken
  effect and the data is high. From then on, it obeys the new mode
  indefinitely. This also returns a complete state, so later tests
  can start from it.

The ordinary calculation runs without interventions. These edits
only compare two evolutions. This gives a finite, moving register.
It does not establish unbounded storage, autonomous selection of
new modes or a stationary halt signal.

## Replay and proof

```sh
python3 -m research recurrent_range 00
python3 -m research recurrent_range 00 --edit 2
python3 -m research recurrent_range 11 --edit 0 --mode --visits 151
python3 -m unittest tests.python.general.test_recurrent_range
lake build Rule30.RecurrentRangeControl
```

The [replay](recurrent_range.py) starts with the actual left period
of 12,238 cells, a fixed 272-cell transition, a 21,600-cell region
and a blank right tail. It evolves one ordinary light cone. No
register law or predicted output enters the update.

For the proof, [the interval calculation](../../../Rule30/RecurrentRange.lean)
keeps the bits known for every eastern continuation. Each turn takes
13 ticks and moves the origin six sites west. The western half-line
regenerates the 19 needed cells. One tick followed by four triples
of ticks trims uncertain bits from the eastern end. The
[three states](../../../Rule30/RecurrentRangeData.lean) each return
to a known state after 16 turns. The [longer check](../../../Rule30/RecurrentRangeSwitch.lean)
establishes the 2,336-turn mode transition for all three states.
