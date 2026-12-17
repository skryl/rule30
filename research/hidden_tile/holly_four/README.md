# Holly Four – keep a four-bit word and test it

A moving packet retains four independent bits for any prescribed
number of cycles. A western command then tests equality with a chosen
four-bit word. The comparison physically delivers a three-bit Holly
packet to the stationary clock. No reader decodes the word to decide
whether to send the signal.

The four-bit packet moves. The detector stays at site −850. The
comparison consumes the stored word. The three-bit stationary register
still has eight states and there is no four-slot stationary queue here.

## Timing

Choose a delay of n cycles and a target from 0 through 15. Use the same
western program for all sixteen possible input words. The starting
packet occupies 29 or 30 sites at origin D = 96n + 126. All sites
farther east are free. The four bits are a projection of a codeword,
so setting a different value can require changing several cells.

On tick 208a + 1, for every a from zero through n, read the following
four sites from most to least significant.

```text
D − 96a + 1      D − 96a + 7      D − 96a + 19      D − 96a + 26
```

They give the original four bits. Each cycle consists of 16 applications
of command 431285. A single command advances a 16-state cycle in 13
ticks and shifts its origin six sites west. Every complete cycle returns
the original label and preserves the entire future western program.

## Physical equality test

The 16 phases have display values
`6 9 1 14 4 10 0 13 7 8 2 12 5 11 3 15`.
For target phase j, rotate by 1 + ((29 − j) mod 16) more steps.
Only the selected phase now has label 14. Command 10809 and four copies
of 327684 send that phase to Holly packet 4 and all fifteen other phases
to packet 7. Command 52183 preserves both results. Pad with copies of
this last command to exactly 21 steps, independent of the target.

At tick T = 208n + 273 the result arrives at the ordinary Holly origin.
The [Tally](../holly_tally/README.md) continuation uses only zero
pulses, which keep the result. The matched packet gives a low at site
−850 at tick T + 1,291 of the first turn. A mismatch gives a high and
the full 69,537-tick trace repeats forever from T.

For **0 ≤ n ≤ 79**, Lean checks every possible start from tick zero.
Both the fixed spatial word and the single-column word occur precisely
on matches, at T + 965 + 69,537k for k ≥ 0. For longer delays, retention,
comparison and the detector theorem after T still hold. The bound of 79
comes from the overlap used to exclude accidental starts before T.
There is one shared pair of periodic exteriors for all sixteen inputs
for each fixed delay and target.

## Causal check

For n ≥ 1, flip just site D + 21 at initialization. After one cycle
the stored value 0001 becomes 0010. The other fifteen values are all
restored unchanged. The exact same western command stream and the same
clock then act on the resulting value. This flip tests the effect of
one physical site. It is an external intervention, not a demonstrated
runtime write from a machine instruction.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_four 1 2 --cycles 2
python -m research hidden_tile_holly_four 1 2 --cycles 2 --flip --turns 2
python -m unittest discover -s tests -p test_hidden_tile_holly_four.py
```

The first replay keeps 0001 and sees no alarm. The second keeps 0010
after the edit and detects the vertical word at ticks 1,654 and 71,191.
The tests also exercise all 256 word and target combinations.

## Lean proofs

- [Core](../../../Rule30/HiddenTileHollyFourCore.lean) checks the sixteen
  transitions, the four readable bits and the comparison commands.
- [Memory](../../../Rule30/HiddenTileHollyFourMemory.lean) proves arbitrary
  retention and fixed-duration discharge to a supplied continuation.
- [Edit](../../../Rule30/HiddenTileHollyFourEdit.lean) verifies the one-cell
  intervention across all sixteen phases.
- [Alarm](../../../Rule30/HiddenTileHollyFourAlarm.lean) connects the result to
  the stationary clock, including the early-start exclusion.
- [Period](../../../Rule30/HiddenTileHollyFourPeriod.lean) proves the shared
  periodic backgrounds.
