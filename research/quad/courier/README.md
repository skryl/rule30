# A moving accumulator uses each write in the next instruction

A one-bit command now changes as it crosses records. The marker
occupies 46 cells. Its first 45 cells are fixed, and the last holds
the accumulator q. Each instruction writes a bit, reads that exact
write as a gate operand, and restores the marker with the **new**
command. Every later instruction stays prepared for either outcome.

The trigger initializes q with the NOR of two literal input cells.
An instruction supplies three bits b, c, d. Its entire operation
takes 33 ordinary Rule 30 ticks.

```text
w       = d XOR q
next q  = b XOR (c OR w)
```

This implements all four unary transitions. With b = c = 0 the
accumulator takes the running parity of the data bits. With b = 1
and d = 0 the output is NOR(c,q). A block with c = 1 discards the
incoming state and sets the next state to NOT b.

## Replay

```sh
make orbit_fast
python3 -m research quad_courier 001000011100001
python3 -m research quad_courier 001000011100001 --inputs 01
python3 -m research quad_courier --check
```

The [encoder](quad_courier.py) groups bits into triples bcd.
The default trigger inputs 00 yield this run.

| Instruction | bcd | Incoming q | Written w | Next q |
| ---: | --- | ---: | ---: | ---: |
| 0 | 001 | 1 | 0 | 0 |
| 1 | 000 | 0 | 0 | 0 |
| 2 | 011 | 0 | 1 | 1 |
| 3 | 100 | 1 | 1 | 0 |
| 4 | 001 | 0 | 1 | 1 |

Changing the second trigger cell to 1 changes the initial state
and both early results. At instruction 2 the two histories merge
when c = 1. The marker carries their common final answer forever.

## One instruction

Coordinates j move one physical site right each tick. A marker
begins at j and its top bit at j+45 holds q. The next instruction
occupies the 48 sites just below j. Its top bit at j−1 holds d.

| Relative tick | Frame sites | Reading |
| ---: | --- | --- |
| 0 | j−1 | d |
| 31 | j−1, j, j+1 | d, 0, q |
| 32 | j−3, j−2, j−1 | b, c, d XOR q |
| 33 | j−48 through j−3 | Restored marker with the gate result |

The decision is one actual Rule 30 update on the three cells in
the tick-32 row. Replacing only the final operand by z in a
**separate diagnostic** changes the next marker's bit to
b XOR (c OR z). Lean proves that its other 45 cells and the
preparation of every subsequent instruction stay correct.
The [tests](../../../tests/python/quad/test_quad_courier.py) also flip individual
writes and follow the changes through the rest of a program.
The scan itself never replaces a cell.

## Two input conventions

**Finite programs between fixed periodic backgrounds.**
The left period is 12,926 and the right background is zero.
Only two cells differ among the four trigger settings. An
optional 000 identity instruction aligns the left background.
The encoder prepares the next record for its arrival by inverting
the lower half of the Rule 30 row with a dummy zero input. The
same preparation works for either actual incoming bit. The
encoder never needs the computed accumulator values.

After the program a common track of 562-cell tiles carries the
answer left by 138 physical sites every 424 ticks. On each tile
the bit controls a fresh write from 1 to NOT q and that write
is copied one tick later. At the next boundary the whole marker
has regenerated. Replacing only its top bit in a diagnostic
redirects every later track observation.

**Arbitrary infinite streams.** The same invariant works for
infinitely many successive instructions. Each initial cell needs
only a finite prefix of the stream for its preparation. For a
stream launched at j = 0, instruction i starts at tick 1 + 33i.
The stored bit is read at physical site 31 − 15i at tick
32 + 33i. Two ticks later that very site carries the next command.
An arbitrary infinite stream can require a nonperiodic left tail.
The finite-program result above has no such input requirement.

## Verification and scope

The [marker proof](../../../Rule30/Quad/GliderCourier.lean) combines
small light cones with a [six-ray uncertainty bound](../../../Rule30/Quad/GliderFringe.lean).
Where an ordinary bound loses too much information, a 64-bit
mask records all allowed continuations of the next six rays.
The kernel checks every permitted transition and every extension
by arbitrary farther material. This proves transport for both
marker values with no assumption on the higher continuation.

The [gate proof](../../../Rule30/Quad/GliderFold.lean),
[compiler](../../../Rule30/Quad/GliderCompiler.lean),
[fixed backgrounds](../../../Rule30/Quad/GliderSeed.lean),
[infinite stream](../../../Rule30/Quad/GliderStream.lean), and
[repeating writes](../../../Rule30/Quad/GliderReads.lean) use that bound
and induction. The unbounded conclusions do not rely on a
finite replay.

The accumulator has two states. The next record is always the
one immediately ahead. An unbounded sequence of write-dependent
updates still leaves the problem of retrieving and revising
previously passed records in a general computation. Turing
universality remains open.
