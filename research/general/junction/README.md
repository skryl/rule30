# Compare two distances in Rule 30

Put one flipped cell on the left of a repeating background and a
31-cell patch on the right. Their distances encode independent
nonnegative integers k and n. One fixed window of nine cells tells us
which integer is smaller. Four ticks later Rule 30 puts the equality
bit at site 3.

```sh
python3 -m research junction 1 2
python3 -m research junction 1 1
python3 -m research junction 2 1
python3 -m research junction 1 1 --commands 00101
python3 -m research junction 1 2 --commands 00101
python3 -m research junction 1 1 --commands 00101 --flip
```

## Read without a clock

Watch sites −1 to 7 on **every** tick, starting at tick zero.
Stop at the first appearance of any of these words. Read left to
right, with site −1 the low bit of the integer in the third column.

| Inputs | Word | Integer | Site 3 four ticks later |
| --- | --- | ---: | ---: |
| k < n | `010101011` | 426 | 0 |
| k = n | `010111100` | 122 | 1 |
| k > n | `110111100` | 123 | 0 |

The first hit occurs exactly at tick **4,141 × min(k,n)**. The
reader needs neither operand nor this formula. The first three
examples all report at tick 4,141. The equality bit is a cell in the
original orbit. On the three possible neighborhoods the four-step
local rule yields the last column. Nothing writes to the row.

## Construct the input

Use the [Compass background](../../compass/overview/README.md) on the whole line. Site j
contains bit (95+j) mod 101 of 863665196630573900275863889223, with
the least significant bit numbered zero.

* Complement the bit at −1 − 4,141k.
* At 606n, place 31 successive bits of `20123965 | (2 << 25)`, low
  bit first. Keep the original background on both sides.

The left input advances by one site per tick along its rightmost
difference. The westbound marker on the right travels six sites to
the left in 41 ticks. After 101 such steps it has moved 606 sites.
Both distances use whole 101-cell tiles, so the two inputs share the
same clock phase. Each encodes a length by repetition alone.

The clock arithmetic gives the candidates for the first arrival.
It takes another argument to exclude a premature match. In every
41-tick step the [strip proof](../../../Rule30/JunctionStrip.lean) checks which
bits are determined for all allowed continuations of the head. Until
the final step the window sees a slice of the stock. The
[quiet proof](../../../Rule30/JunctionQuiet.lean) checks every phase of that
stock and every intermediate row of the final approach. Neither
contains a report. The [meeting proof](../../../Rule30/JunctionMeet.lean)
tracks the left bit and verifies the three cases. The
[output proof](../../../Rule30/JunctionOutcome.lean) includes the exact seed,
the unchanged tails, the first report and the equality cell.

## What a finite automaton cannot do here

Regard the origin as the separator of an input `a^k b^n`. Each
`a` expands to 4,141 stock cells on the left. Each `b` expands to
606 stock cells on the right. The two end patches are fixed.
The equality detector recognizes the nonregular language
`{a^k b^k | k ≥ 0}` on this ordered input format. The order of the
letters itself can be checked by a finite automaton.

Even a scanner allowed a special separator transition cannot do this
in a single left-to-right pass with finitely many states. With m
states, some two left lengths i < j ≤ m give the same state. Supply
the same j right blocks after either prefix. The scanner must return
the same answer in both cases, but Rule 30 accepts only the second.

[JunctionLanguage](../../../Rule30/JunctionLanguage.lean) proves this for
the actual lists of cells on both sides. The theorem `unbounded`
even allows arbitrary computation of the m-valued summary and
arbitrary processing of the right input once that summary is given.
The result establishes a specific unbounded comparison. It gives
neither an arbitrary pushdown machine nor a universal computer.

## Use the answer as data

Install a receiver strictly **left of the flipped bit**. This leaves
the first report and equality bit unchanged for every pair. When
k ≤ n, that bit can start a [programmable counter](../../compass/feedback/README.md).
The preparation depends only on k and the commands. A single left
half works for all n. For k = 1 and the same five commands `00101`,
the counts are as follows.

| Tick | Base site | n = 1 | n = 2 |
| ---: | ---: | ---: | ---: |
| 4,983 | −146 | 1 | 0 |
| 5,803 | −266 | 2 | 0 |
| 6,623 | −386 | 3 | 0 |
| 7,443 | −506 | 0 | 1 |
| 8,263 | −626 | 0 | 2 |
| 9,083 | −746 | 1 | 0 |

The final command-line example flips only site 3 at tick 4,145 on a
diagnostic copy of the first column. It now follows the second column.

In general the counter starts at tick 4,141k + 842. Every 820 ticks
its base moves 120 sites left. A zero command increments a positive
count and preserves zero. A one command resets a positive count and
takes zero to one. On the left the initial background now has phase
`stock(0,j−93)` beyond an explicit finite margin. On the right it is
still `stock(0,j)`. Both periods and phases are fixed across inputs
and finite programs.

[RaySupply](../../../Rule30/RaySupply.lean) prepares an arbitrary future left
half given two common boundary histories. [JunctionBoundary](../../../Rule30/JunctionBoundary.lean)
proves that those histories agree until the equality bit is written
for k ≤ n. [JunctionControl](../../../Rule30/JunctionControl.lean) proves the
handoff, single-cell diagnostic, later commands and fixed backgrounds.
The namespace is `Rule30.Rotor.Front.Pair.Compass.Junction`.

The open step is to use the resulting state to initiate further
operations on unbounded memory for as long as needed. This
construction uses one comparison followed by a supplied program.
