# Three live registers and an unbounded sequence of carry digits

The [three-register controller](METER_CHAIN.md) also works on a simple
input with a single variable cell. Its three instruction bits and the
high bits of its two accumulators are the first five digits of an
unbounded sequence of physical bits. The order of the digits and their
interpretation come from the orbit. All the updates are ordinary Rule 30.

## One literal chooses the entry phase

The row contains zeros to the west of site 5, a literal bit at 5, three
more zeros, a fixed 192-bit header at 9 and a repeating 20-bit pattern
starting at 201. [Field](../../../Rule30/LampStopBorrowToggleContactOctetField.lean)
proves that every tick copies the literal onto a fresh pair of previously
blank moving rays. Its physical location at tick t is 5 − t.

Meanwhile, every 12,288 ticks starting at tick 157, read offsets 0 to 8
**to the right of physical site t**, including that site. The two control
flags both stay high at every visit. The other seven bits give three
registers in the order instruction, first accumulator, second accumulator.

| Visit | Tick | Literal 0 | Literal 1 |
| --- | ---: | --- | --- |
| 0 | 157 | 6, 3, 1 | 4, 1, 2 |
| 1 | 12,445 | 1, 2, 0 | 7, 1, 0 |
| 2 | 24,733 | 4, 1, 2 | 2, 3, 3 |
| 3 | 37,021 | 7, 1, 0 | 5, 2, 3 |

Setting site 5 advances these three registers by exactly two visits
forever. The phase statement covers the nine cells. Farther west the
orbits can differ in additional ways.

## Where the next digits are

[FieldWire](../../../Rule30/LampStopBorrowToggleContactOctetFieldWire.lean)
checks the exact return of the entire moving half-line from offset 9
eastwards every 12,288 ticks. The moving left edge keeps entering fresh
space. Consequently each comparison below has a rightmost difference.

For digit i compare visit 0 with visit 2ⁱ, at the same moving offsets.
Take the rightmost differing offset. The bit there complements between
**any** pair of visits spaced by 2ⁱ. The next digit lies strictly to its
west. The low five positions are fixed for both literal values.

| Digit | Moving offset | Physical role |
| ---: | ---: | --- |
| 0 | 7 | Low instruction bit |
| 1 | 5 | Middle instruction bit |
| 2 | 4 | High instruction bit |
| 3 | 2 | High bit of the first accumulator |
| 4 | 0 | High bit of the second accumulator |

[FieldDigits](../../../Rule30/LampStopBorrowToggleContactOctetFieldDigits.lean)
proves that the first m positions show every binary assignment during
the first 2ᵐ visits and continue to do so. The displayed order can differ
from conventional binary counting. For any digit i, sample every 2ⁱ
visits. Digit i flips, digit i+1 toggles under control of i, and i+2
toggles under a two-input AND of i and i+1 with fixed choices of polarity.
Those polarities depend on the chosen orbit and digit.

## The raw changes matter

[Cascade](../../../Rule30/LampStopBorrowToggleContactOctetCascade.lean)
proves that **any** adjacent pair realizes one of eight operations
on a two-bit number u. Each operation is u + c or c − u modulo four.
The 24,576 cells immediately east of the pair determine the operation
for the next visit independently of its current value.

[FieldCarry](../../../Rule30/LampStopBorrowToggleContactOctetFieldCarry.lean)
shows that for every i there are pairs of visits 2ⁱ apart, arbitrarily
late, selecting different operations on the pair with low bit i+1.
Every ray farther east than digit i agrees at those two visits.

[FieldTouch](../../../Rule30/LampStopBorrowToggleContactOctetFieldTouch.lean)
finds a raw one-tick causal test at each depth. For the first four
links a change to the preceding digit alone changes the next digit
one tick later. A larger gap may require changing an intermediate ray.

[FieldEdit](../../../Rule30/LampStopBorrowToggleContactOctetFieldEdit.lean)
also proves a test through an entire update. Whenever a given digit
changes, find the last tick before the next visit at which its second
eastern neighbor is zero. Such a tick exists because 12,288 is even.
Flip only its first eastern neighbor then. The target now keeps its old
value at the next visit. All rays farther east than the edit keep their
original values forever. This is a counterfactual experiment. No edits
are used in normal execution.

With literal 1, the AVX replay finds digit 5 at offset −3. Its first
update from 0 to 1 is canceled by flipping only physical site 12,441
at tick 12,443. At the next visit, tick 12,445, read site 12,442.
This sixth position is a replay example. The unbounded-depth test in
Lean applies independently of the numerical position.

## Limits

The construction provides a single evolving sequence with arbitrarily
many physical digits. Selecting another observation time does not give
a machine a random-access write port. The causal edits test dependence,
and the higher positions are located by an external comparison. An
autonomous program would need to control which data are changed, use
the results to direct future instructions and produce a local halt
signal. These moving observations do not provide a stationary alarm.

## Replay

```sh
make orbit_fast
python3 -m research.general.lamp_stop.borrow_toggle_field 1 6 --cancel 5
python3 -m research.general.lamp_stop.borrow_toggle_field 0 6 --clock
python3 -m unittest tests.python.general.test_lamp_stop_borrow_toggle_field
lake build Rule30.LampStopBorrowToggleContactOctetFieldEdit
```

The clock option prints the 129 packed checkpoints used by FieldWire.
The replay locates each offset by comparing raw slices of the same
Rule 30 run. Requested depth increases the required time exponentially.
