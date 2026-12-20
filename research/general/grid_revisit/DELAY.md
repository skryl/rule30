# An unbounded delay writes a persistent bit

Watch the same 17 cells at physical sites −175 through −159 on
every tick of one ordinary Rule 30 orbit. Stop at the first of the
two words below. Neither the clock phase nor the input length is
needed to recognize a report.

| First word, west to east | Dot product | Raw bit at −175 |
| --- | --- | --- |
| `01000000100101100` | Odd | 0 |
| `11101010101011101` | Even | 1 |

For two binary input words of equal length, the dot product counts
positions with a 1 in both. The number of positions can be arbitrarily
large. The [main Lean theorem](../../../Rule30/GridRevisitPhaseDelayWave.lean)
proves that **neither word appears earlier** and that the first one is
correct. It also proves the bit continues to drive infinitely many
register updates. It makes no assertion that the other word can never
occur after the first report.

## How time becomes a bit

1. Each input pair occupies 119 ordinary product records. Of these,
   73 repeat the two independent inputs, 13 multiply fixed ones, and 33
   multiply fixed zeros. Each record costs 4342 ticks less 34 ticks if
   both bits are high. The [encoder](../../../Rule30/GridRevisitPhaseDelayInput.lean)
   writes the two words into separate instruction slots. It never
   computes their product.
2. Write L for the number of pairs, D for their dot product and
   K = 208L − D. The same low pulse arrives on ray 0 after exactly
   2482K ticks. Ray 0 is at physical site t at tick t.
3. An alternating hold and invert program extends indefinitely to the
   west. The initial western period is 169422, the eastern background
   is zero, and both are independent of the input. The pulse becomes
   a raw 1 after another 500 ticks at site 2482K − 175.
4. One pair of instructions costs 7484 ticks, moves the live cell
   2482 places west and inverts its value. Thus it takes exactly K
   pairs to reach site −175. At tick 9966K + 500 the cell equals 1
   if K is even, equivalently if D is even.
5. The [same ongoing orbit](../../../Rule30/GridRevisitPhaseDelay.lean)
   inverts this cell again every 7484 ticks, 2482 sites farther west.
   A separate diagnostic copy that changes only site −175 at the
   first report reverses every later value on that trajectory.

The stationary word detects the first report. The subsequent live
register moves west. The construction does not give a stationary
reusable counter or a universal halt test.

## Why there is no premature report

[A packed Lean check](../../../Rule30/GridRevisitPhaseDelayIdle.lean)
rules out both words at every possible offset inside two successive
idle slots, for every phase and all four unary operations. This also
covers the [indirect lookup](JUMP.md). The advancing pulse can enter an
instruction before the stationary cells have passed its western end.
[Open-boundary checks](../../../Rule30/GridRevisitPhaseDelayScan.lean)
prove that this part of the instruction still shows the idle values.
The [stage bound](../../../Rule30/GridRevisitPhaseDelayStage.lean)
covers the entire path up to the last active read. A separate check
of that read rules out both words until the live cell is written.
The [smaller sampled detector](../../../Rule30/GridRevisitPhaseDelayClock.lean)
can instead compare just the endpoints at ticks 500 + 9966n.

## Replay

Run from the repository root with `orbit_fast` built for the fast
path. The replay runs a continuous first-hit search for each word,
then checks the ordinary continuation or the one-site diagnostic.

```sh
python -m research.general.grid_revisit.grid_revisit_phase_delay 1 1
python -m research.general.grid_revisit.grid_revisit_phase_delay 1 0 --flip
python -m unittest tests/python/general/test_grid_revisit_phase_delay.py
```

On AVX-512 the first example reported 0 at tick 2063462 and later
returned 1, 0, 1. The second reported 1 at tick 2073428. Its
diagnostic edit changed that 1 to 0, giving later values 1, 0, 1.
The [tests](../../../tests/python/general/test_grid_revisit_phase_delay.py)
also regenerate the [certificate data](../../../Rule30/GridRevisitPhaseDelayScanCheck.lean)
and check that changing either input leaves the other's slots intact.
