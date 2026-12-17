# A seven-appendant cyclic tag program with a stationary alarm

One periodic Rule 30 program accepts all eight three-bit tapes and
the empty tape. Its cyclic appendants are

```text
00, 1, 00, 11, 01, 10, 11
```

Each step consumes the first bit. A one appends the current word. A
zero appends nothing. The next step uses the next appendant, wrapping
after seven steps. Once empty, the tape stays empty.

Lean verifies **every source step for arbitrarily many rounds** on
the same Rule 30 orbit. The initial register selects the input and
the periodic exteriors are common. Every step takes 36,861 ticks.
The exact first missing high depends on when the tape first empties.

| Starting tape | First empty step | First missing high at site −869 |
| --- | --- | --- |
| Empty | 0 | 1,438 |
| 000 | 3 | 112,021 |
| 001 | 5 | 185,743 |
| 010 | Never | None |
| 011 | Never | None |
| 100 | 5 | 185,743 |
| 101 | 7 | 259,465 |
| 110 | Never | None |
| 111 | Never | None |

The four nonhalting inputs return to their starting tape after
28 steps, or 1,032,108 ticks. Their entire traces at site −869
are identical, with a period of seven steps or 258,027 ticks.
A halting trace differs only by missing highs, once per source
step starting at the indicated tick.

## The queue and its physical readout

Starting from 111, the first seven steps are

```text
111 → 1100 → 1001 → 00100 → 0100 → 100 → 0010 → 010
```

Starting from 101, the same controls give

```text
101 → 0100 → 100 → 0000 → 000 → 00 → 0 → empty
```

The evolution requires no outside reads or writes. For observation,
the five queue bits padded with zeros and five occupancy flags can
be sampled directly in two adjacent rows at offsets 1,008 and 1,009.
The [locations](../../../Rule30/HiddenTileHollyNineSevenRead.lean) depend only
on the cursor. Site −529 at offset 1,009 always gives one if the
queue is nonempty and zero otherwise. Flags distinguish an empty
queue from a queue of zeros.

The stationary alarm goes further. The [same two fixed local words](../holly_nine_countdown/README.md)
used for the countdown work without any clock or cursor lookup.
The 4,096-tick vertical word and the 4,580-site spatial word
begin exactly 952 ticks after the start of each empty step. Lean
excludes matches at every other time.

The finite limit is important. The seven cursors together see 25
distinct words, up to five bits long. At any single cursor only
eight nonempty words and the empty word fit. One register phase
encodes a whole word. Physical access to all five bit positions
does not make five independent writable bits.

## How it is implemented

The [general nine-state compiler](../holly_nine_program/README.md)
uses 100 register visits for a table. This example uses three.
The first visit tests phase 4 for empty. The two following visits
rewrite the stored phase and leave the alarm line clear. Each
cursor has a fixed assignment of phases to possible words.

* [Seven](../../../Rule30/HiddenTileHollyNineSeven.lean) checks closure of
  the seven catalogues, all nine initial tapes and the physical
  transitions. Theorem `computed` proves the register follows the
  original cyclic tag system.
* [SevenAlarm](../../../Rule30/HiddenTileHollyNineSevenAlarm.lean) proves
  exact alarm recognition and the relation between whole sensor
  traces.
* [SevenCycle](../../../Rule30/HiddenTileHollyNineSevenCycle.lean) proves
  the cycle, the first losses and a common encoding for all inputs.
* [SevenRead](../../../Rule30/HiddenTileHollyNineSevenRead.lean) locates
  the raw data and occupancy cells.

## Replay

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_nine_seven 101 --steps 7
python -m research hidden_tile_holly_nine_seven 111 --steps 28
python -m unittest discover -s tests -p test_hidden_tile_holly_nine_seven.py
```

The [replay](hidden_tile_holly_nine_seven.py) evolves a single
initial row and samples every tick at site −869. It reconstructs
the tape from raw cells, independently checks the register phase
and compares against the source operation. The source simulation
only checks the result. It never feeds information into Rule 30.
