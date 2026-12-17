# A linear-size occurrence clock for two-counter feedback

One sampled tap can recognize an exact return of an arbitrary
protected prefix with **one anchor bit and a chain of one-bit
dividers**. This removes the exponential word storage of the
[unit-speed observer](../valve_track/README.md). The clock uses
the observed symbols throughout each request. All acceptance
dates are unchanged.

The observer and its address map, latches, command logic and
communication remain external. The dividers count occurrences
of a symbol. This is a growing counter and does not establish
an autonomous Rule 30 computation.

## Clock

On activation at tick `a` latch the current symbol. Every later
occurrence of the same symbol feeds one event into a chain of
binary dividers. Other samples leave every latch unchanged.
The final carry is the return pulse. A newly activated clock
also emits an initial pulse.

At tap `i` the second half of a cycle complements the first half.
Put `P = 2^i`. Every interval of `2P` ticks contains exactly `P`
copies of the anchor symbol. The last tick of the first such
interval, `a+2P`, has that symbol. It therefore supplies the
`P`-th event, the first carry of `i` dividers. The argument
repeats from the new pulse. It works for every starting phase
and does not depend on a fixed list of tap positions.

At protected width `w > 0` use tap `w−1`, so the anchor and
latches together need exactly `w` bits. At width zero the
clock is always high. The output at a later tick uses that
tick's real sample. Changing it to the opposite bit suppresses
a positive-time pulse if the anchor is unchanged.

## Preserving the schedule

The online scout starts each new clock at the tap where the
candidate changed. It retains the unit-speed catch-up procedure
and discards the reference word. The writer starts its primary
clock on the newest protected target immediately at acceptance.
Its second clock, on the preceding tap, measures the two old
warm-up intervals by waiting for its first positive return.
For width one each warm-up takes one tick, and for width zero
it vanishes. Once both previous recording time and tap discovery
are covered there is the usual travel interval. After the
second warm-up, the first primary pulse matching the current
target accepts the write.

At scanner width `d` and writer width `w`, the three clocks
together use at most `d+2w` stored bits. This excludes measured
addresses, geometric travel, the instruction table and controller
state. Each divider chain uses a ripple carry. Neither bounded
logic depth nor local communication is established.

## Sensor motion

For a request testing at most six targets starting at index
`w`, the primary, auxiliary and target taps fit in eight
consecutive indices. Reserve one timing or target path for
each residue modulo eight. The path follows the largest known
index in that residue class. The addresses retained across
successive requests keep their paths. This includes the two
clocks throughout relocation.

The allocation uses eight timing and target paths, seven
operand and alarm paths, two scanner paths, the arithmetic
head and the stationary input. These nineteen sensors have
radius at most eight. Every movement stays within one physical
cell per tick. The radius-eight sensor covers the moving
17-cell arithmetic head. The remaining radii are at most two.

## Lean verification

Build with `lake build Rule30.TwoSixValveLearnPort`. Names are
in `Rule30.Two.Six.Valve.Learn`.

- `next_state`, `budget`, `exact_clock` and `suppressed` give
  the untimed update, latch bound, exact pulse law and effect
  of a changed final sample.
- `Scan.unique`, `discovered` and `available` project the old
  address scanner to a cursor with no temporal word.
- `erase` and `executes` prove every positive-size request has
  a unique result at exactly the previous date after removing
  the writer's word. The resulting interface carries width and
  a timestamp labeling the semantic trajectory.
- `relocate`, `Active.request` and `routed` give continuous
  clock access on the eight rotating paths, with no loss of the
  already recorded observations.
- `visible` and `physical_iff` give the stopped predicate and
  halting equivalence from the finite loader row. They retain
  the previous Track execution as a mathematical witness for
  the arithmetic and record semantics. The projected scanner
  and requests implement its timing without storing its words.

## Replay

```sh
python3 -m unittest discover -s tests -p 'test_two_six_valve_learn.py'
python3 -m research two_six_valve_learn
python3 -m research two_six_valve_learn --halt
python3 -m research two_six_valve_learn --finish --max-rays 28
```

The scalar routine updates one-bit latches. The replay batches
observations using fixed-size column masks, counting the actual
matching bits and selecting the first carry within each block.
The tests compare every release, launch and acceptance through
the header with the temporal-word implementation.

| Zero-input program | Boot | Header accepted | Alarm |
| --- | ---: | ---: | ---: |
| Increment X and loop | 22665 | 26289289 | 0 |
| Halt | 32043 | 12005675 | 1 |

The complete increment run accepted at 938026121 after 28
tap discoveries and 75 candidate comparisons. It selected the
next increment and reported zero. The new primary clock uses
one anchor and 24 divider bits at this point. The old reference
would have contained 16777216 bits.
