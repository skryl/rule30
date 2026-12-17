# A stationary register for two ternary digits

All nine [eastbound arrivals](../holly_nine/README.md) now return
to the same eleven sites. A single western program works for every
starting phase. Reading the register as **two independent trits**,
the seven-instruction program `4124031` performs

```text
(a, b) → (b, (a + b) mod 3).
```

For example, starting with (1, 2), successive passes give (2, 0),
(0, 2), (2, 2), (2, 1), (1, 0), (0, 1), (1, 1) and (1, 2).
Each new digit becomes an operand on the next pass. No intervention
is needed between passes. Lean proves this update for every starting
pair and every number of passes with the same periodic exteriors.

This supplies one more distinguishable state than the earlier
eight-state register. It leaves room for eight data symbols and an
empty symbol. Storage is finite. No unbounded queue or halt detector
follows from the register alone.

## How the return works

The pattern starting at site zero identifies the phase. The shortest
pattern is eight bits and the longest eleven. No two patterns agree
for their entire common length. Everything farther east is arbitrary.

The transmitter sends its defect through the period-101 Compass
medium with distance parameter 1,031. A common 585-cell receiver
collects the nine possible signals. During the next 449 ticks each
branch exposes a different 24-bit message while preserving the same
two boundary bits on the western edge at every tick. This is what
lets all branches share the rest of the program.

Two short landing programs convert those messages back into register
phases. Both are permutations. The first uses five elementary
commands, the second six. Each instruction spends ten elementary
commands total on the landing and the operations before launch and
after landing. Every time, exactly **12,287 Rule 30 ticks** elapse
and the output returns to site zero.

| Digit | Before launch | Landing | After landing |
| --- | --- | --- | --- |
| 0 through 5 | j spins for digit j | First | 5 − j spins |
| 6 | None | First | Key 1 |
| 7 | Key 1 | First | None |
| 8 | None | Second | Four spins |

A spin increments the phase modulo nine. Key 1 costs five elementary
commands and merges one pair of inputs. The two landing programs
have different permutation parity. The complete phase tables appear
in the [raw replay](hidden_tile_holly_nine_return.py).

## Replay

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_nine_return 5 4124031
python -m unittest discover -s tests -p test_hidden_tile_holly_nine_return.py
```

Phase 5 means (1, 2) under the encoding 3a + b. The sample run
reaches phase 6, or (2, 0), at tick 86,009. The replay constructs
one initial row, evolves ordinary Rule 30, and checks the defect,
the message and the register at each visit. The decoder checks the
result without supplying any input to the next visit. The finite
replay constructs only the needed part of the western program.

## Formal statements

* [Edge](../../../Rule30/HiddenTileHollyNineEdge.lean) and
  [Chart](../../../Rule30/HiddenTileHollyNineChart.lean) use sets of five-bit
  endings to certify the 449-tick receiver despite unknown eastern
  continuations.
* [Receive](../../../Rule30/HiddenTileHollyNineReceive.lean) and
  [Install](../../../Rule30/HiddenTileHollyNineInstall.lean) prove the common
  boundary history and recover all nine messages.
* [Land](../../../Rule30/HiddenTileHollyNineLand.lean) and
  [Second](../../../Rule30/HiddenTileHollyNineSecond.lean) check the two
  landing programs.
* [Return](../../../Rule30/HiddenTileHollyNineReturn.lean) proves the visit
  time and register location. Its `observed` theorem identifies the
  phase from sites 0 through 10.
* [Run](../../../Rule30/HiddenTileHollyNineRun.lean) and
  [Period](../../../Rule30/HiddenTileHollyNinePeriod.lean) establish repeated
  execution. An eventually periodic instruction sequence admits
  common periodic exteriors with a finite input patch.
* [Example](../../../Rule30/HiddenTileHollyNineExample.lean) proves the two
  independent increment programs `012345` and `21033201` and the
  repeated ternary recurrence in theorem `trits`.
