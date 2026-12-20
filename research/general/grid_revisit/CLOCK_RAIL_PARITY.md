# Arithmetic with a writable parity digit

Rule 30 executes eight different instructions on a nonnegative
integer. All instructions use 905 literal cells and take exactly
645 ticks. A conditional update can now **read parity and preserve
the entire old value**. Increment and decrement update the digit
for the next instruction and propagate a carry or borrow when needed.

An infinite repeating suffix executes on one Rule 30 orbit. Every
unread instruction is the corresponding literal word at its command
boundary. The same suffix gives the same periodic exterior for either
input bit and any two prefixes of equal length. A one-command repeat
also keeps its phase across different prefix lengths. An optional stationary detector tests
for zero after a finite program.

## Operations

The count is `N = 2i + (1−b)`. The pulse train contains `i` periods.
Its marker has bit `b = 1` for even values. A record generates a
number of pulse periods determined by the actual incoming marker.
Every record spends 43 periods. Thus generating 44 adds one pair
to the counter and generating 42 removes one pair.

| Code | Condition | Effect | Periods if even | Periods if odd | Marker |
|---|---|---|---:|---:|---|
| `+` | always | add one | 43 | 44 | flip |
| `-` | always | subtract one | 42 | 43 | flip |
| `.` | always | hold | 43 | 43 | keep |
| `~` | always | toggle the low bit | 43 | 43 | flip |
| `E` | even | add two | 44 | 43 | keep |
| `O` | odd | add two | 43 | 44 | keep |
| `e` | even | subtract two | 42 | 43 | keep |
| `o` | odd | subtract two | 43 | 42 | keep |

A false condition leaves the integer unchanged. All theorems on
arithmetic assume that any requested subtraction fits. For example,
`o` at zero is valid and leaves zero alone, while `o` at one would
underflow.

At tick zero the input bit occupies site −2. The 19-ray adapter
begins at −3. Instruction `j` begins at site `−22−905j`, extending
west. The lower digit and the remaining number of pairs are both
available to the next instruction without any external action.

## Replay

```sh
make orbit_fast hidden_tile_pin
python -m research.general.grid_revisit.grid_revisit_clock_rail_parity 'EO~++EOe-o.' 0
python -m research.general.grid_revisit.grid_revisit_clock_rail_parity 'EO~++EOe-o.' 1
python -m research.general.grid_revisit.grid_revisit_clock_rail_parity '~' 1 --alarm
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_clock_rail_parity.py'
```

| Input | Numbers from the moving diagnostic |
|---:|---|
| 0 | 0, 2, 2, 3, 4, 5, 5, 7, 7, 6, 6, 6 |
| 1 | 1, 1, 3, 2, 3, 4, 6, 6, 4, 3, 1, 1 |

The diagnostic watches command `j` beginning at tick `4 + 645j`,
ray `21 + 905j`, where ray `r` is physical site `t−r`. It counts
highs at 15-tick intervals until the first low. That count is the
number of pairs. Five ticks after the low, one ray east, it reads
the even bit. This is an optional external readout.

With `--alarm`, a finite program ends with an extra `O` word so every
positive integer, including one, has a positive upper part. The
[eleven-ray test](CLOCK_RAIL_COUNTER.md) turns that upper part into
the marker selecting a fast or inhibited front. A fixed window of
sites −773 through 0 reports if and only if the result is zero. The
receiver uses only program dimensions. With `~`, input one reports
at tick 213154 and input zero is permanently silent.

## Proofs and limits

The command search followed both marker trajectories through the
same raw word, matching widths and pulse gains simultaneously.
The [packed certificates](../../../Rule30/GridRevisitClockRailParity.lean)
record every step. Lean checks both marker cases of every instruction
against arbitrary incoming pulse counts.

* [Run](../../../Rule30/GridRevisitClockRailParityRun.lean) and
  [Input](../../../Rule30/GridRevisitClockRailParityInput.lean)
  prove execution on arbitrary continuations and terminal transfer.
* [Stream](../../../Rule30/GridRevisitClockRailParityStream.lean)
  proves every valid prefix of one infinite program, its literal words
  and its periodic tail. [Digit](../../../Rule30/GridRevisitClockRailParityDigit.lean)
  proves the optional moving readout.
* [Check](../../../Rule30/GridRevisitClockRailParityCheck.lean)
  proves the all-time zero alarm.
* [Quint](../../../Rule30/GridRevisitClockRailParityQuint.lean)
  transfers the upper count and marker to a five-value digit at digit
  four. The reverse direction from digit zero inverts the marker while
  preserving the upper count.

The instructions still follow the preloaded program order. The
stationary detector has a finite program endpoint. A conditional
transfer to a different future instruction sequence and independently
updatable unbounded storage remain open. Universality remains open.
