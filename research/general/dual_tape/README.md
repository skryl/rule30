# Two passes over independently chosen pairs

Choose any finite list of pairs. Give each pair a fresh second
selector. In a single Rule 30 orbit, **every first write is read by
the second pass on the same two rays**. There is one row showing all
first results and the immediately following row shows all second
results. The low result at each destination supplies the first
selector for the next one.

The first selector comes from NAND of raw input cells 21 and 32.
Only the program determines the negative part of the initial row.
Every program has the same period-12,238 left tail and blank right
tail. There are no operational edits.

[Local writes](../../../Rule30/RecurrentDualWrite.lean) ·
[Return path](../../../Rule30/RecurrentRelay.lean) ·
[Chain](../../../Rule30/RecurrentDualTape.lean) ·
[Simultaneous tape](../../../Rule30/RecurrentDualBoard.lean) ·
[Single-site tests](../../../Rule30/RecurrentDualTrace.lean) ·
[Replay](recurrent_dual.py)

## One pair

An instruction ABC supplies data A and B and a second selector C.
The first selector G is computed on the incoming packet. A zero
selector complements the low bit, a one complements the high bit.
The other bit is preserved. In symbols,

    first   = (A XOR NOT G, B XOR G)
    second  = (first.low XOR NOT C, first.high XOR C)
    next G  = second.low.

Choose local coordinates with the start of the incoming packet at
zero. Write y = site − tick. The low bit stays on y = −9 and the
high bit stays on y = −5 through both passes.

| Tick | Sites | Physical values |
| ---: | --- | --- |
| 0 | −9, −5, −3 | A, B, C |
| 3 | 71, 72, 73 | 1, 0, NOT G |
| 4 | 72 | G |
| 58 | 49, 50, 51 | first.low, NOT C, 0 |
| 58 | 53, 54, 55 | first.high, C, 0 |
| 59 | 50, 54 | second.low, second.high |
| 1,252 | −504 | next G on the short schedule |

Both operations at tick 59 are literal Rule 30 gates. The first
writes are their left inputs. Fixing A, B and G and varying C changes
both second outputs while preserving both first outputs. C is encoded
in the instruction. This choice is fresh at every address.

[Two more visits](../../../Rule30/RecurrentFold.lean) occur on the same rays.
At tick 60 both second outputs are complemented. At tick 61 the
low site shows their XOR and the high site shows B. These two visits
use the same instructions and have no additional control inputs.

## A short run and a comparison

```sh
python3 -m research recurrent_dual 11 101 010
python3 -m research recurrent_dual 11 101 010 --edit 0 low
```

Use a triple ABC for each destination. The replay prints the start
tick and low preload site for each pair. The comparisons change
exactly one site. The input row is the same in both runs.

| Pair | Preload | Selector | First | Second | Next selector |
| ---: | --- | ---: | --- | --- | ---: |
| 0 | 101 | 0 | 00 | 01 | 0 |
| 1 | 010 | 0 | 11 | 01 | 0 |
| 0 after edit | 101 | 0 | 10 | 11 | 1 |
| 1 after edit | 010 | 1 | 00 | 10 | 1 |

At tick 474, site −143 alone is inverted. The second low bit at
tick 475, site −142 changes. The next selector at tick 1,668,
site −696 also changes. It chooses the other target at the next
destination.

For every program and input the proof covers four possible changes.

| Single altered cell | Effect on all subsequent selectors |
| --- | --- |
| G at tick 4 | Invert |
| Low first write at tick 58 | Invert |
| High first write at tick 58 | Preserve |
| Low second write at tick 59 | Invert |

The first two stored outputs each affect exactly their own second
write. An initial selector edit can also be combined with one of the
three later edits. The effects on future selectors combine by XOR.
The comparison restores a complete legal packet and exactly the same
unread program. This includes every configuration of both data bits
and both selectors.

## A common pair of rows

Number the destinations starting at zero. Use E(0) = 0 and

    E(i+1) = E(i) + 32 × 2^(1800 + 38 E(i)).

The active packet reaches pair i at tick 416 + 13E(i) and site
−192 − 6E(i). At checkpoint n, take the row at tick 416 + 13E(n).
For every programmed i ≤ n use site

    −192 + 13E(n) − 19E(i)

as its local origin, then the same offsets in the table above.
All the preloads occur simultaneously. All of their first writes
appear 58 ticks later. All the second writes appear at tick 59.
One diagnostic edit of any first result changes precisely its own
second write among these simultaneous outputs.

The timing uses the [power-of-two return](../recurrent_program/README.md).
The original encounters occur at different times. Their alignment
by recurrence does not send information across the whole array
in a single tick. The theorem about a change reaching every later
selector concerns a change during the original execution.

## What the proof uses

Each ordinary short instruction takes 96 turns of 13 ticks, moving
576 sites left. There are two custom 19-cell commands, 46 copies
of the background command, a phase correction and 47 more background
commands. [The correction](../../../Rule30/RecurrentAlign.lean) preserves the
carried bit for either polarity of each opposite pair of phases.
The two custom commands and correction are selected from fixed
tables. Equal-time return allows insertion of any multiple of eight
turns. The Lean checker verifies the full 102-site packet in each
of 128 cases and the protection of the rest of the control tape.

The short schedule in the replay omits the huge waits. The same
local instructions execute in sequence, with one result controlling
the next destination. The simultaneous tape uses the longer schedule.
Its first wait exceeds 2^1800 turns.

## Limits

The second pass uses independent programmed selectors. Only the low
result travels into the next destination. The chain of pairs is
finite and the final selector continues indefinitely. At later
checkpoints the same two passes can run again from the preloads.
There is no unbounded sequence of programmed passes on both outputs,
no autonomous choice of a new address, and no fixed-site halt signal.
