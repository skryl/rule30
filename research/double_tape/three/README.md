# A stationary trit with a physical conditional branch

`Rule30.DoubleTapeThreePatch` proves an indefinitely reusable three-state
controller on ordinary Rule 30 rows. Every 404 ticks it reads two state
sites and two control sites at fixed positions. The incoming tape is shared
among all three starting states. It supports a pair of noncommuting
permutations and a one-cell switch into a non-injective transition.

| Key | Packed word at sites −28 through −3 | Outputs on states 0, 1, 2 |
| --- | ---: | --- |
| 0 | 38156294 | 1, 2, 0 |
| 1 | 5687143  | 2, 1, 0 |
| 2 | 39241575 | 2, 1, 1 |

Words use the low bit at the left site. State 0 has site −2 low. Otherwise
site 7 distinguishes 1 (low) from 2 (high). Key 0 has site −28 low.
Otherwise site −3 distinguishes keys 1 and 2 in the same way. The latter
two words differ only at site −3. The readout theorem `Live.physical`
applies at every return. Its hypotheses include the full carrier and tape
invariant. Four isolated cells alone do not force the update.

## Programs

* `physical` executes any sequence of three-entry tables on a single
  row, one table per 2020 ticks. `compiled` verifies all 27 functions with
  five keys apiece. The five-key encoding depends only on the table.
* `branch` executes the 162 conditional instructions. Select one entry,
  two distinct outcomes for that entry and any values for the other two
  entries. The first five keys rearrange the input so that just the
  selected entry reaches state 2. The next key is 1 or 2. The final five
  keys map the results to their requested destinations. Every instruction
  takes 4444 ticks. The polarity of its pin depends only on its table.
* `probe` locates that literal pin at site −3, 2020 ticks into the
  instruction. `intervention` proves that changing it then chooses the
  corresponding branch 2424 ticks later and leaves all subsequent commands
  available. No intervention is needed for the ordinary execution theorem.

A useful example is the table pair (0, 1, 0) and (0, 1, 2). It keeps
states 0 and 1 unchanged and tests the pin only in state 2. The latter
outcome can persist through an arbitrary following permutation stream.

## Construction and scope

The marker rides a period-101 background. Its three phases satisfy two
overlapping observations. In state `q`, the first word at site −2 has
width `2+10q` and value 2, 3415 or 1394519. After `9q` further ticks,
the word beginning at site `−2+9q` has width `2+2q` and value 2, 8 or 35.
This secondary condition is important for the collision proof.
`Drive.first` certifies all nine collisions by checked one- and three-tick
strides. `Drive.arrive` advances the resulting eastbound marker in ten-tick
legs and `Drive.next` restores both observations at the fixed station.

The lower tape uses left permutivity at the cut at frame index −406.
Every key consumes 378 background bits and a 26-bit word. For each tick
before return, `Drive.border` proves agreement with the background at
the first cut cell and in the OR of both cut cells. This suffices to
invert the lower strip even when the second raw bit is concealed.
`Down.send` therefore gives one lower preimage for all incoming trits.

The infinite tape is a consistent limit of finite prefixes.
`Live.periodic` gives an ultimately periodic left input for every
ultimately periodic key sequence. The common right carrier is blank from
site 22 onward. The three initial states vary only at sites −2, 7 and 9.
States 0 and 2 differ only at −2. For finite tests, `Patch.physical`,
`Patch.tables` and `Patch.branches` allow arbitrary exterior cells
outside 404 lower bits per key and a 42-bit header.

This is finite control. The infinite-stream theorem takes the ordered
instructions and pins as inputs. An autonomous two-counter machine would
still need to generate future pin values or select future instructions
from its mutable counters. The proof gives no all-tick halt detector.

## Replay

`double_tape_three.py` constructs the finite prefix by inverting the
lower strip, then samples one forward Rule 30 cone. It checks both
observations at every return, including the final return.

```python
from research.double_tape.three.double_tape_three import Branch, emit, trace

b = Branch(2, 0, 2, 0, 1)
keys = b.commands(False) + emit((1, 2, 0))
assert trace(keys, 2)[11::5] == [0, 1]
assert trace(keys, 2, flips=[5])[11::5] == [2, 0]
```

```sh
lake build Rule30.DoubleTapeThreePatch
python3 -m unittest discover -s tests -p test_double_tape_three.py
```
