# Every nine-state update with a physical alarm

The [stationary register](../holly_nine_return/README.md)
can now run any of the **387,420,489** functions from nine phases to
nine phases. Each update returns to sites 0 through 10 after
**1,228,700 ticks**. The same western program handles all inputs and
can contain a sequence of different tables.

Each update first tests whether the incoming phase is 4. This phase
can stand for the empty tape, leaving eight distinct codes for
nonempty tapes. The test produces the [physical alarm](../holly_nine_countdown/README.md)
at site −869. Only this test can send an input-dependent signal to
that site, so an intermediate 4 cannot cause a false alarm.

This is a complete finite-state machine on nine phases. Its controller
can repeat indefinitely. The register still distinguishes only nine
states at each step. Increasing the duration or the number of tables
does not give it unbounded storage.

## How a table runs

1. Instruction 5 observes the input and permutes the register. The
   compiler compensates for this known permutation.
2. A sequence of nine blocks fixes the requested outputs in order.
   Each block uses eleven quiet instructions. If the desired output
   was already assigned, the compiler merges the current value into
   that output. Otherwise it exchanges two values.
3. The next table uses the same sites and the same timing as the
   first. No observation affects which instructions are executed.

A quiet instruction has fewer than five preliminary commands.
Its defect cannot reach the sensor. The 162 words in
[Key](../../../Rule30/HiddenTileHollyNineKey.lean) cover every ordered
transposition and merge, including the identity cases.
[Plan](../../../Rule30/HiddenTileHollyNinePlan.lean) proves that later blocks
leave earlier assignments undisturbed.

[Program](../../../Rule30/HiddenTileHollyNineProgram.lean) proves that the
resulting stream of 100-instruction updates computes the requested
tables. A periodic table stream has common periodic exteriors.
The following three measurements apply to update n, beginning at
tick 1,228,700 × n.

| Offset | Observation |
| --- | --- |
| 0 | The register encodes the incoming phase. |
| 952 | Both the spatial and vertical alarm words start exactly when that phase is 4. |
| 1,438 | Site −869 is high for all other phases and low for phase 4. |

The alarm words admit no occurrences at other times. For two inputs
running the same program all sensor samples outside the possible
missing highs agree, including intervening visits.

## Cyclic tags within a finite catalogue

[Atlas](../../../Rule30/HiddenTileHollyNineAtlas.lean) interprets each phase
as one whole queue word. A cyclic program can use a different book
of words at each cursor, with phase 4 always reserved for empty.
The transition table for a cursor deletes the head, appends the
current appendant only for a one, and stores the result in the next
book. The catalogue is part of the compiled program.

The correctness hypothesis is explicit. Every tape reached by the
source run must fit in the book for its cursor. As a sufficient
condition, `closed` checks that each entry's successor fits its next
book. Under that hypothesis `Loaded.detect` proves the alarm words
begin exactly at the stated offsets of empty steps. No catalogue
lookup is needed to detect emptiness during the run. The construction
still requires a finite catalogue in advance.

## Compile and replay

```sh
python -m research hidden_tile_holly_nine_program 570210458
make orbit_fast preload_fast
python -m research hidden_tile_holly_nine_program 570210458 --replay 3
python -m unittest discover -s tests -p test_hidden_tile_holly_nine_program.py
```

The [compiler](hidden_tile_holly_nine_program.py) prints the 100
instructions. The optional full replay evolves a single Rule 30 cone
and checks every message and register visit. The example sends phase 3
to phase 2. It is significantly slower than the tests, which check
all 162 short words and replay both inputs of one physical merge.
