# A generated command at every step forever

[Splice](../splice/README.md) feeds an OR result to the high bit of a
19-bit instruction. An initial row with an eventually periodic
western half and a blank eastern tail now does this indefinitely.
The same exterior works for both initial bits. A finite prefix and
a repeating list of pairs (mode, operand) fix the program and may
affect the western period.

[The all-time theorem](../../../Rule30/PentaSpliceContinuous.lean) applies
to every operation index i on one orbit. If d is the current
accumulator, the physical cell at tick 65i + 13, site −27i − 4 is
b OR d. The high bit directly selects the next operation. Its result
appears in the next register at tick 65i + 65, site −27i − 20. The
program chooses to copy or invert that high bit.

[Memory](../../../Rule30/PentaSpliceMemory.lean) compares two interventions
at any operation. Set the generated command bit to zero or one,
leaving the rest of that row identical. If every later operand is
zero, the two register readings differ forever, as do every pair
of subsequent generated command bits. The modes may vary. A later
operand of one would cause both OR results to be high.

This retains **one writable bit**. Each operation still obtains a
fresh operand from the preset west. There is no unbounded queue,
and the moving coordinates describe measurements. This result
does not provide a stationary halt detector.

## Building the row

1. [Tape](../../../Rule30/PentaSpliceTape.lean) proves that any k operations fix
   92k western cells, independently of the future. Longer initial
   prefixes agree on all these cells.
2. [Loop](../../../Rule30/PentaSpliceLoop.lean) proves that every operation
   returns the physical packet and the next western tape. This
   remains true for both choices in the intervention test.
3. [Period](../../../Rule30/PentaSplicePeriod.lean) converts the exact return of
   the western field into a finite encoding with a periodic exterior.
   With n initial pairs and r repeating pairs, the length of the finite
   patch plus the western period is bounded by
   `92(n+r) + 8 + 2^(130(n+r))`. This is an existence bound. The
   replay avoids materializing a potentially very long period.

For a pure cycle of r pairs, let T = 65r and D = 92r. On the ray
starting at j and moving one site east per tick, the bit after T
ticks equals the initial bit at j+D, for every j strictly west
of −D. [Columns](../../../Rule30/PentaSpliceColumns.lean) proves this recurrence
uniquely determines the rest of the initial tape from one block and
the fixed phase-three packet. Either initial bit can then be installed.

```sh
make preload_fast orbit_fast
lake build Rule30.PentaSpliceColumns
python -m research penta_splice_cycle 10 00 00 00 --count 1024
python -m research penta_splice_cycle 10 00 00 00 --count 1024 --edit 512
python -m unittest discover -s tests -p test_penta_splice_cycle.py -v
```

The installer packs each moving column into T bits. It computes the
next column by a prefix XOR of the OR of its neighbors. The replay
evolves ordinary Rule 30 over the exact light cone, checking the
whole exposed western return at the first cycle, every generated
instruction and every register. The count sets only the replay
horizon.
