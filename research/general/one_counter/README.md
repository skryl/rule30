# Reading a marked queue with one external counter

A [Queue](../../compass_queue/overview/README.md) can be read once in a fixed order. For
**every** marked cyclic tag table and finite input, an alarm occurs
if and only if the source reads a one at the marked instruction.
[One.exact_signal](../../../Rule30/OneClock.lean) proves both directions for
every valid framing of the ordinary Rule 30 orbit. An empty tape
without a marked event stays silent. There is no timeout.

The reader has program-specific finite control and one nonnegative
integer with zero tests and unit changes. It never moves a probe to a
chosen address, writes a cell, saves a row or revisits a row. The
number of elementary counter operations per incoming bit is bounded
by a table-dependent constant. This constant can be enormous.

**The reader is external.** A row may be arbitrarily wide, and the
integer can grow without bound. A [finite-state observer](../cook_monitor/README.md)
of this moving movie has a decidable eventual alarm language for a
fixed table, even with the entire row at every tick. Padding the input
by a computable function preserves that restriction. Identifying a
halt by a local Rule 30 pattern remains open.

## What the reader receives

The two exteriors are zero. At ordinary tick t the row starts at
physical site t−1 and continues west through the leftmost one. A
delimiter ends the row. [Framing is unique](../../../Rule30/OneFrame.lean).
There are no command boundaries, gap measurements or tick numbers
in the stream.

Ignore the first P rows, where P is the period of the header. Group
the rest into consecutive pairs. A clock with U = P/2 states selects
every U-th pair, starting with the first. On a selected pair the
**gap** counts cells from ray −3 down through the first one. The
**width** counts from the same ray through the leftmost one. Growth
trials use width even between clock pulses.

Each measurement can be used twice without saving its value. At
tick t, ray j is physical site t+j. In this moving frame the next
row y and current row x satisfy

```
y[j] = x[j] XOR (x[j+1] OR x[j+2]).
```

Keep x[−1] and x[−2]. The second row recovers the first row from
east to west by the same XOR. Hold two pending bits to discard the
two extra cells at the west end. [OneStream](../../../Rule30/OneStream.lean)
checks this serial implementation, including the last two cells.

## How a decision is made

Use the first selected pair to load the gap. On subsequent clock
pulses subtract one for each cell of the gap. If a subtraction
would underflow, remember a strict increase. Use the second row
to add the gap back. This restores the old count on a miss and
loads the larger count on a hit. Count clock pulses modulo seven,
restarting at each strict increase.

| First increase | Second increase | Decision |
| --- | --- | --- |
| 1 | Unneeded | One |
| 2 | 1 | Zero |
| 2 | 4 | Empty tape |

These are [consequences of the physical returns](../../../Rule30/OneRead.lean).
A marked one triggers the alarm. An unmarked one with a nonempty
appendant starts a write. In this case skip the restoration so the
register is zero before the write. Other nonempty steps advance the
phase and resume the gap test immediately.

## How one counter can time a write

Fix m phases, maximum appendant length bounded by W ≥ 2, block
size B = 32(W+2)m+1 and radix R = 8ᴮ. Prepend (B−1)(L−1) zeros to
a nonempty L-bit input. This adds whole silent laps of the table.
Represent the empty input by a single zero. The initial length is
always 1 modulo B. Track that residue, adding the length of each
appendant. [OneStart](../../../Rule30/OneStart.lean) proves the marked event
is unchanged.

For the proof, let n be the number of completed pops including the
present one, u the surviving tape before the append, k = n + |u|,
and K = 8ᵏ. Write b for the [octal body](../../../Rule30/OneOctal.lean) of the
appendant, with digits 4 and 6. The survivor opens at master age
s = 8ⁿ(body(u)+2). The next command opens at X = s+bK. We have
K/2 < s ≤ 2K. The reader knows b and k modulo B. It is never given
k, K, n, s or X.

1. Load the table constant C = 32Ub·8^(k mod B). On the next pair
   compare C with 2b times the first row's width. For a failed
   comparison multiply C by R and try again on the following pair.
2. To do this with one counter, subtract a unit at a time. After
   underflow add R for each excess unit and set a debt bit. On the
   second row pay off the debt at rate R and then add R per unit.
   This leaves R times the old count. Without underflow restore the
   original value at rate one. [OneMeter](../../../Rule30/OneMeter.lean)
   includes equality and all zero cases.
3. [First success](../../../Rule30/OneScale.lean) occurs on trial ℓ = ⌊k/B⌋
   counting from zero. Now C = 32UbK. Subtract 64 and then 32 per
   subsequent pair. On every selected pair compare the gap to the
   remaining count before subtracting. The first strict increase
   reloads the gap and starts the next read.

At master age t the count on a selected pair is 16P(X−t)+32ℓ.
For every earlier t the [gap bound](../../../Rule30/OneGap.lean) is at most
16P(X−t). The key is that an earlier multiple of a power of two
cannot be too close to a legal octal opening. At X the gap exceeds
3n, whereas 32ℓ ≤ n by the padding and the bound on append lengths.
[OneWrite](../../../Rule30/OneWrite.lean) verifies the return, including the
time spent on the trials. [OneReach](../../../Rule30/OneReach.lean) covers
all intermediate pairs and unbounded source runs.

## Replays

For the table `1,` with phase 1 marked, the initial one generates
the next one. A second table `0,` generates a zero instead.

| Event | Generated one | Generated zero |
| --- | ---: | ---: |
| First opening | 256 | 256 |
| Read initial one | 2,304 | 2,304 |
| Start countdown | 2,306 | 2,306 |
| Read from the new queue | 14,592 | 10,496 |
| Decide at phase 1 | 30,976, alarm | 30,976, zero |
| Detect empty tape | Already stopped | 129,280, silent |

Each tick is the **first** row of a pair. The decision is available
after its second row. AVX-512 replay agreed on 244 and 1,012
complete rows respectively, including a zero beyond each left edge.
The [Lean replay executable](../../../tests/OneReplay.lean) independently
matched every inspected pair on the generated-one run. These
finite checks are separate from the theorem.

```sh
lake build Rule30.OneClock
make orbit_fast
python3 -m research one_counter --verify
python3 -m research one_counter --rules '0,' --ticks 129281 --verify
python3 -m unittest discover -s tests -p test_one_counter.py
```

The demonstration stops at its requested tick cap and rejects
initial patches above its size limit. A capped run supplies no proof
of permanent silence.
