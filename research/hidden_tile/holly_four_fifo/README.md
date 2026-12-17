# Four written bits in a moving FIFO

The [Holly Four packet](../holly_four/README.md) can now act as
a four-slot queue. One operation drops the oldest bit, advances the
three waiting bits in order and writes one bit at the youngest end.
Every operation takes 650 ordinary Rule 30 ticks and moves the packet
300 sites west. An infinite operation stream runs on one orbit.

Write the slots as a b c d, oldest first. The four operations are

| Instruction | Next slots | Source of the new bit |
| --- | --- | --- |
| `0` | b c d 0 | Fixed command |
| `1` | b c d 1 | Fixed command |
| `C` | b c d d | Copy the live youngest slot |
| `N` | b c d ¬d | Invert the live youngest slot |

Four independent `0` or `1` commands can load any of the 16 words
from **any** starting state. Commands `C` and `N` have a common western
program for all input states. They admit data from the running packet.
No cells need changing after initialization.

## Physical readout and feedback

Let X be the packet origin when an operation starts. At elapsed tick
zero, read b and c at X + 11 and X + 9. The youngest bit d is the
complement at X. After five ticks the oldest bit a is the complement
at X + 22. Those four values are the queue entries themselves.

The new bit appears, complemented, at X − 300 on tick 650. After
three more shifts the same physical bit value shows up at X − 1,178
on tick 2,605 as the complemented oldest bit. The equality holds for
every later choice of instructions. Under repeated `N` the admitted
bits alternate forever. Their phase comes from the live initial d.
This moving readout and the stationary alarm serve different roles.

Each operation consists of 50 elementary commands. All but two are
431285, the 16-state rotation. The two exceptions, indexed from zero,
are checked on every possible input, with the same remaining program
and with unrestricted space east of the packet.

| Instruction | First exception | Second exception |
| --- | --- | --- |
| `0` | 96070 at 0 | 188823 at 18 |
| `1` | 96070 at 0 | 336156 at 17 |
| `C` | 96070 at 2 | 435930 at 19 |
| `N` | 327498 at 5 | 377524 at 21 |

## Stationary comparison

For a finite program of n operations place the initial packet at
X = 300n + 126. Attach the Four equality test for a chosen target.
At T = 650n + 273 the final comparison has reached the ordinary Holly
register. Site −850 loses a high exactly at T + 1,291 + 69,537k on
a match, relative to a mismatch using the same program and target.
For every finite program, **no other tick differs** between the two
sensor traces, including before the comparison.

For n ≤ 25, both fixed detector words recognize the exact match from
tick zero. The only starts are T + 965 + 69,537k on a match. For
longer programs the same word guarantee is proved from T onward.
The earlier individual word starts in those longer runs remain
unclassified. The traces on mismatches repeat forever from T.

## Examples

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_four_fifo 0000 0110NCNN 1101 --turns 2
python -m research hidden_tile_holly_four_fifo 0000 NNNNNN 1010
python -m research hidden_tile_holly_four_fifo 0001 NNNNNN 1010
python -m unittest discover -s tests -p test_hidden_tile_holly_four_fifo.py
```

The first program loads 0110, then visits 1101, 1011, 0110 and 1101.
The two observed word starts are 6,438 and 75,975. The next two runs
have identical western controls and differ in their initial youngest
logical bit. The first of those runs finishes at 1010 with a word
starting at 5,138. The second finishes at 0101 with no match.

## Scope and Lean results

The moving store retains four bits. Its head does not yet determine
what gets appended. The two feedback instructions use only the
youngest slot. Every turn writes exactly one bit. The final test
consumes the queue and then runs the stationary three-bit circuit.
There is no unbounded cyclic tag tape here.

- [Keys](../../../Rule30/HiddenTileHollyFourFifoKeys.lean) and
  [Data](../../../Rule30/HiddenTileHollyFourFifoData.lean) verify every command
  sequence and each of 64 packet transitions.
- [Run](../../../Rule30/HiddenTileHollyFourFifoRun.lean) verifies the literal
  slot locations and the reread of a written bit.
- [Stream](../../../Rule30/HiddenTileHollyFourFifoStream.lean) proves infinite
  execution, reread at every turn and periodic exterior existence for
  an eventually periodic controller.
- [Alarm](../../../Rule30/HiddenTileHollyFourFifoAlarm.lean) verifies the finite
  program test and common periodic exteriors for all 16 input states at
  each fixed program and target.
- [Demo](../../../Rule30/HiddenTileHollyFourFifoDemo.lean) proves the four
  independent writes and the infinite inversion example.
- [Clock](../../../Rule30/HiddenTileHollyFourFifoClock.lean) proves the exact
  comparison of sensor traces at all ticks for every program length.
