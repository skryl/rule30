# One physical cell and one bit of memory

Watch site **2** on every tick, starting at zero. Report the first
time the same site reads **0 twice in succession**. One remembered
bit suffices. There is no program counter, row delimiter, armed
time or moving address.

The same event is the [first missed beat of a local oscillator](../flare_heartbeat/README.md).
The column repeats every eleven ticks until an expected high bit
goes missing. The two-zero test is a shorter way to detect the break.

```python
previous_zero = False
for bit in column_two:
    if previous_zero and bit == 0:
        return True
    previous_zero = (bit == 0)
```

For every input of [Panel](../flare_panel/README.md), the word
appears if and only if a one reaches the marked second instruction
of the cyclic program `(1, 1, 01)`. This includes the empty tape. A
zero and a one have both appeared at site 2 by tick 1 for every
such input. Thus neither one-bit test at this same site works.

[Cut](../flare_cut/README.md) on its specified tapes and
[Grove](../flare_grove/README.md) on power-of-two flag lists
also have the exact two-tick alarm. All three observe the existing
physical layouts unchanged. The observer can call this cell the
origin by translating the entire installation two sites left.

| Installation | Input | Marked command | First 000 at sites 1–3 | First 00 at site 2 ends | First 0011 at sites −2–1 |
|---|---|---:|---:|---:|---:|
| Panel | `0101` | 1 | 38 | 39 | 40 |
| Panel | `10` | 4 | 324 | 325 | 326 |
| Panel | `0011` | none | never | never | never |
| Cut | `01110` | 25 | 4614 | 4615 | 4616 |
| Grove | `0001` | 287 | 26922 | 26923 | 26924 |
| Grove | 15 zeros then 1 | 2567 | 244282 | 244283 | 244284 |
| Grove | 16 zeros | none | never | never | never |

## Why this column is safe

An [armed Flare receiver](../../../Rule30/CompassQueueFlareGate.lean) has
the specified period-143 western background and four cells 0001
at position 9+13n. For **every n** and **any cells farther east**,
site 2 follows a rotation of the period-11 sequence `01111011111`
while waiting. The sequence excludes 00, including across the
boundary between repeats. A release can be arbitrarily late.

After a release the wave approaches at one cell every two ticks.
The quiet trace continues while its front is east of site 2.
On the last two ticks with the front at site 2, every allowed wave
profile still gives a one there. When the front reaches site 1 the
three possible five-cell profiles have low-site-first values 8, 16
and 24. Each begins with 000. With Rule 30 this forces another zero
at site 2 one tick later. The spatial 0011 follows on the next tick.

* [Column.waiting, incoming and contact](../../../Rule30/CompassQueueFlareColumn.lean)
  handle all quiet and contact phases.
* [Column.time and equivalence](../../../Rule30/CompassQueueFlareColumnTime.lean)
  prove the equivalence and exact first time, including windows
  straddling the release. If the spatial test never fires, the
  column test stays silent forever.
* [Column.panel, date, cut and grove](../../../Rule30/CompassQueueFlareColumnPrograms.lean)
  connect this directly to the marked cyclic executions. Panel's
  first marked command 3k+1 gives the first completed 00 at 39+286k.
* [Column.three and minimal](../../../Rule30/CompassQueueFlareColumnThree.lean)
  give the spatial equivalent for first reports and the one-tick
  lower bound at this site for n=0.

These receivers solve the readout problem for the indicated programs.
They offer no guarantee for arbitrary Queue installations or universal
tables. In particular the [short-pattern obstruction](../alarm/README.md)
applies to a different encoder and program.

## Reproduce the physical scan

```sh
lake build Rule30.CompassQueueFlareColumnThree
make orbit_fast
python3 -m research compass_queue_flare_column panel 10
python3 -m research compass_queue_flare_column cut 01110
python3 -m research compass_queue_flare_column grove 0000000000000001
python3 -m research compass_queue_flare_column grove 0000000000000000
python3 -m unittest discover -s tests -p test_compass_queue_flare_column.py
```

The [replay](compass_queue_flare_column.py) passes only site 2 to
the two-tick matcher. Two spatial scans and a literal command loop
independently cross-check it. The two 16-flag runs used AVX-512
through tick 246000. Perpetual silence follows from Lean.

## A selected command of an arbitrary table

[Column.response](../../../Rule30/CompassQueueFlareColumnFocus.lean) applies
to **any** cyclic tag program, marked phase and finite tape w. Choose
a prefix length k at installation. On the [Focus](../flare_focus/README.md)
row the same two zeros at site 2 occur iff k ≤ |w| and the source
is marked after k steps. This includes testing the first generated
head when k = |w|. The encoder handles a wrong phase or an excessive
index with a fixed silent board.

[Column.scheduled](../../../Rule30/CompassQueueFlareColumnScheduled.lean)
extends the two-tick detector to **any live index**, even past the
first generation, given the correct elapsed duration as well as the
index. It tests a one at the selected head. If the opening is at
physical tick T, a one causes the first completed 00 at 314 + 209T.
On a separate copy, flipping only the launch tap at T reverses the
verdict on the remaining run. These are prepared, one-shot tests.
They do not detect a different launch or find an unknown halt date.

On tape `1`, slot zero of `(1, ε)` creates a one at the next slot.
At tick 98 this generated bit controls the key at site 10351. Site 2
first completes 00 at tick 20796. The table `(0, ε)` creates a zero
instead, at tick 66 and a different site. Its ordinary run stays
silent. Flipping that one tap forces a report at tick 14108.

```sh
lake build Rule30.CompassQueueFlareColumnScheduled
python3 -m research compass_queue_flare_column_focus
python3 -m unittest discover -s tests -p test_compass_queue_flare_column_focus.py
```

## Flip the bit that decides the report

At any scheduled trial up to and including the first mark, make a
separate copy of the orbit and flip only site 10 at the trial tick T.
Leave the observer's memory intact. On the edited run the column
behaves as follows.

* A hit becomes permanent silence. There is no 00 at any time.
* A miss becomes a first 00 at ticks T+14 and T+15, even if the
  ordinary orbit would never fire.

On Panel input `10`, change the miss at tick 24 to bring the first
completed pair forward from tick 325 to tick 39. Start again and
change the hit at tick 310 to suppress it forever. Each copy uses
one flip. The ordinary installation requires no intervention.

[Column.intervention](../../../Rule30/CompassQueueFlareColumnHistory.lean)
includes the window crossing the edit. [The three applications](../../../Rule30/CompassQueueFlareColumnTested.lean)
cover Panel, Cut and Grove. [The tests](../../../tests/python/compass_queue/test_compass_queue_flare_column.py)
replay both directions through 599 ticks after the edit using just the
raw column. Lean covers the unbounded future.

```sh
lake build Rule30.CompassQueueFlareColumnTested
python3 -m unittest discover -s tests -p test_compass_queue_flare_column.py
```
