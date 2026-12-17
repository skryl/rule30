# An arbitrarily late pair of echoes

Choose any nonnegative integer `n`. An autonomous Rule 30 run can now
use the [equality receiver](../equal_retry/README.md) on copies numbered
`8n` and `8n+1` of a recurring signal. Copy 0 is the generated head.
The stationary alarm still observes two consecutive zeros at site 2
from initialization. Its first missed high on positive branches is
known exactly. Negative branches keep their heartbeat forever.

The same two-bit program is used throughout. Input `00` drains
without producing a head. For each of `01`, `10`, `11`, removing
either the later pair's western wake or its surviving high preserves
the verdict. Removing both reverses it. These are controlled loss
experiments on ordinary trajectories. Earlier echoes are left alone.

## Why the delay works

The rightmost 38-cell source recurs in its moving frame every 16,384
ticks. The command ray recurs every 2,048 ticks. Define

```text
D = 16384 n
H = 32 D + ((-71 D) mod 143)
initial source start   = 5309139 + H - D
aperture tick and site = 165904 + D, 5309137 + H
first missed high      = 10784175 + D + 2 H     (positive branches)
```

At tick 0 place the canonical source at its translated start.
Reverse Rule 30 westward to choose an initial finite patch that
gives the original successful receiver translated by `H` at tick
`D`. Source recurrence makes the two specifications compatible.
The correction modulo 143 keeps the same clock phase. The entire
row west of 200 retains the original periodic background at
initialization. Everything beyond the 38 source cells is blank.

All original source visits remain present at their original times,
shifted east by `H - D`. The normal reader has no role in running
the automaton. No clock or source edits occur in the ordinary run.

## What is shared

All four inputs yield exactly the same western receiver at tick
`D`. They can differ only at the 38 reserved cells then. At tick
zero the western preparation **can depend on the input**. The
encoder reverses from a fixed receiver using the two raw source
columns. It never asks whether the program halts. In the one-turn
replay the 16 cells just before the payload differ on all four inputs.

This is a family of separately initialized appointments. It does
not establish that a single receiver accepts infinitely many late
signals, that the repeated high detects a halt by itself, or that
arbitrary cyclic tag computations have a physical alarm.

## Check the claims

* [Generic delay and source preservation](../../../Rule30/FlareEchoDelay.lean)
* [Translated loss trials from tick zero](../../../Rule30/FlareEchoDelayFilm.lean)
* [Full period and authentic source reads](../../../Rule30/PentaEqualLateSource.lean)
* [Alarm equivalence and timing](../../../Rule30/PentaEqualLate.lean)
* [Causal pair at arbitrarily late dates](../../../Rule30/PentaEqualLateLoss.lean)

```sh
python -m research penta_equal_late --turns 1
python -m unittest discover -s tests -p test_penta_equal_late.py
```

The one-turn AVX-512 replay checks the complete prepared row at
tick 16,384 and all thirteen western apertures at tick 182,288.
The three active inputs give the following contact points.

| Input | Copy 8 tick | Site | Wake sites removed |
|---|---:|---:|---:|
| 01 | 20,184 | 5,837,277 | 1,265 |
| 10 | 19,160 | 5,836,253 | 1,240 |
| 11 | 43,736 | 5,860,829 | 1,300 |

Copy 9 is 2,048 sites and ticks farther on. Lean extends the
aperture checks to the full stationary trace and all choices of
`n`. For `n = 1` the predicted first missed high is 11,849,217.
