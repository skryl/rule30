# A recurring Rule 30 receiver with an all-tick test

The [original Grid](../../../Rule30/PentaTollEastStrikeGridInstall.lean) repeats
a [Duet pickup](../duet/README.md) and two
[Strike launches](../../forward_loom/b75_strike/README.md) every **524,288 ticks**.
All inputs come from the orbit. The western program is fixed before the
finite input is placed at sites 8 and above, followed by a blank east.
Every slot restores the eight-site packet and the required western supply.

[Filter.unedited](../../../Rule30/PentaTollEastStrikeGridFiltered.lean) allows any
of the sixteen Boolean functions of the two raw pickups in each slot.
The selected function can change on any ultimately periodic schedule.
[Memory](../strike_grid_memory/README.md) instead retains a bit
across slots and reads one fresh eastern cell at a different coordinate.
[Paired and Heartbeat](../strike_grid_paired/README.md) combine
both raw pickups with a saved bit. The [bounded FIFO](../strike_grid_fifo/README.md)
reports only after the queue has emptied. Its [arbitrary-length
extension](../strike_grid_append/README.md) carries an appended
pair behind every intervening original head. Both use one fixed
[spatial detector](../../../Rule30/PentaTollEastStrikeGridFifoPlate.lean) on
every tick.

The [two-rule cyclic receiver](../strike_grid_cyclic/README.md)
covers every initial word by tracking occupancy of the generated
suffix. A generated pair also enables [single-symbol writes](../strike_grid_write/README.md)
or [whole-block writes](../strike_grid_block/README.md).
[Dual](../strike_grid_dual/README.md) holds two live pickups in
one packet and routes their Boolean result back to the writer.

## What a slot measures

Use zero-based slots. All offsets below are relative to
`524288*k` on the same unedited orbit.

| Offset | Sites | Observation |
| --- | --- | --- |
| 0 | 0 to 7 | Toll packet 1 |
| 69,108 | 168 | First raw bit `a` |
| 69,116 | 165 | Second raw bit `b` |
| 69,537 | 0 to 7 | Packet `i = a + 2*(1-b)`, with `a` at site 5 and `1-b` at site 4 |
| 69,556 | −8 | Bit `i` of the programmed mask |
| 70,515 | −4,976 to −397 | Strike word iff the programmed bit is high |
| 183,726 | −4,976 to −397 | Strike reference word |
| 524,288 | 0 to 7 | Toll packet 1 again |

Mask 10 copies the first bit and gives the original Grid. Mask 8 selects
raw `10`, since the later bit is complemented before the lookup.
Mask 0 suppresses every input. These masks act on the western commands
that physically produce site −8, so the observer can use one fixed test.

[Gate](../../../Rule30/PentaTollEastStrikeGridGate.lean) checks two 19-cell
western commands per mask and the packet dependencies through five
more spins. [Control](../../../Rule30/PentaTollEastStrikeGridControl.lean)
then uses the two ordinary Grid flights, which merge the two possible
phases before the second launch. [Stock](../../../Rule30/PentaTollEastStrikeGridStock.lean)
constructs a single western row for the whole program. Returning the
western supply suffices for a finite description of the periodic tail.
The packet itself need not recur for that argument.

## A detector at one fixed site

For any nonnegative tick `t`, check the 4,096-bit
[Strike trace](../../../Rule30/ForwardLoomB75StrikeSensor.lean) at site −881
starting at `t` and again starting at `t+113211`. Equivalently check
the two 4,580-cell spatial words at those two ticks. The answer is
positive exactly when `t=524288*k+70515` and slot `k` admits its inputs.
Neither detector needs a clock or an externally supplied slot number.

[Window](../../../Rule30/PentaTollEastStrikeGridWindow.lean) proves both directions.
The first launch has a unique possible trace in its protected interval.
A start too early would require a second trace there at the wrong time.
A start in the second launch interval would require two distinct traces
in that interval. For the last part of a slot the proposed second trace
falls in the next slot's first interval, again at the wrong time. This
covers startup and every boundary, even when the next mask changes.
A single unpaired spatial word or trace does not have this guarantee.

## Period 14 and a limitation

The [filtered encoding](../../../Rule30/PentaTollEastStrikeGridFiltered.lean)
uses mask 8 in slots `5,19,33,...` and mask 0 elsewhere. Its enabled
pickup condition is exactly `k%14=5 ∧ a=1 ∧ b=0` on its own orbit.

[Causality](../../../Rule30/PentaTollEastStrikeGridCausality.lean) proves that
the current and later commands cannot change the current pickup pair
if the previous commands agree. Earlier commands can affect later
inputs. In particular, if four negative examples cover all four pickup
pairs at slot 5, changing only the periodically enabled mask cannot
repair this family. Any nonzero mask accepts at least one negative
there. Mask 0 loses every positive forever.

The literal eight-rule experiment with repeated payload `010` exhibits
all four raw pairs. These are **numerical observations** on the specified
finite inputs. The Lean obstruction takes coverage as a hypothesis.

| Input word | Raw `a b` in slot 5 | Mask 8 |
| --- | --- | --- |
| `00100` | 00 | silent |
| `00101` | 11 | silent |
| `11110` | 01 | silent |
| `11111` | 10 | fires |

These examples concern one literal eastern encoding. The results do not
supply an eastern sender that makes the pickups equivalent to a source
machine's delivery events. Such a sender still needs protection against
unrelated highs and a proof of delivery in the same Rule 30 orbit.

## Replay

Run from the repository root.

```sh
make orbit_fast preload_fast
python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid -v
python -m research penta_toll_east_strike_grid 0000011 --scan
python -m research penta_toll_east_strike_grid 0000011 --masks 8 --scan
python -m research penta_toll_east_strike_grid 0000011 --lyric 6
```

The [replay](penta_toll_east_strike_grid.py) builds the needed finite
western prefix by loading commands in reverse order. It samples all
slots from one initial row. The optional scan searches every complete
pair of vertical windows whose cones fit that prefix. The last such
single-site sample is at tick `524288*slots-881`. The Lean theorem covers
all ticks of the infinite row. Generating several slots this way is
slower than the one-slot smoke tests.

For an equivalent right-half simulation, [Controller.spliced](../../../Rule30/PentaTollEastStrikeGridStock.lean)
allows one slot of western stock at a time. Keep the true evolved right
half and reconstruct the next slot's 524,288 western cells from its own
command. For an observation at site `i` and offset `t`, the condition is
`i-t ≥ -524288`. In particular the entire right half at the next boundary
is exact. [Controller.serial](../../../Rule30/PentaTollEastStrikeGridStock.lean)
proves agreement after any number of such cuts. The retained eastern
prefix can shrink by one slot width on every cut.
