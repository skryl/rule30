# A counter decision selects a later operand

The marker just beyond a unary count does two jobs. It determines whether
the **next three ticks** remove a block or leave the count unchanged.
It also determines which of two moving binary digits will reach a NAND
accumulator much later. The two digits change by addition with carry
while the count runs down.

A comparison theorem isolates this connection. Switch just one marker
from 1 to 0 on a second copy of the orbit, at any visit with six or more
blocks remaining. The next three ticks leave one extra block. At the
receiver, the modified orbit loads the low digit of the original orbit
where the original loads its high digit. Both the elapsed time and the
remaining distance can be arbitrarily large.

```sh
python3 -m research watch_stagger 8 --bits 1 1 0
python3 -m research watch_stagger 8 --bits 1 1 0 --change 2
python3 -m research watch_stagger 100 --bits 1 1 0 --ops '1?0-1?'
python3 -m research watch_stagger 100 --bits 1 1 0 --ops '1?0-1?' --change 50
```

In the first pair of runs, site 73 at tick 300 is decisive.

| Tick | Ordinary orbit | Comparison orbit |
| --- | --- | --- |
| 300 | Six blocks and a 1 at site 73 | Six blocks and a 0 at site 73 |
| 303 | Five blocks | Six blocks |
| 480 | At site 1 the receiver sees 1 | At site 1 it sees 0 |
| 568 | Site 2 holds the high digit, 1 | Site 2 holds the low digit, 0 |
| 569 | First 01 at sites 0 and 1 | No 01, ever |

In the second pair, the next NAND and conditional test use the selected
digit. The normal run reports at tick 3829. Changing just the marker
at tick 1740 gives a first report at 3429. The ordinary computation
has no external intervention. The detector is active at every tick.

## Input and countdown

Use the twelve-cell blocks of [Watch Far](../far/README.md). Let `d` and
`r` be the right and left counts. At site 1 begin `d+8` copies of the
integer 1992, each written low bit first to width twelve. The payload is

```python
32254866 | a | (b << 2) | (c << 15) | (extra << 187)
```

The input bits `a,b,c` occupy only sites `97+12*d`, `99+12*d` and
`112+12*d`. The nonnegative upper suffix `extra` is arbitrary.
The left half uses the compiled period-155 controller from
[watch_stagger.py](watch_stagger.py), independent of all three input
bits and the right count.

After eight crossings, visit `j` occurs at tick `240+30*j`. For
`0 ≤ j ≤ min(d,r)` there are exactly `k = d-j` complete leading
blocks at that visit. Put `p = (3-b-2*c+j) mod 4`. Let `u` be its
low bit and `v` its high bit, so each addition flips `u` and writes
`v XOR u` to the next high digit.

| Site | Value |
| --- | --- |
| `1+12*k` | Marker `a` |
| `23+12*k` | Low digit `u` |
| `36+12*k` | High digit `v` for marker 1, low digit `u` for marker 0 |
| `41+12*k` | High digit `v` for marker 0 |

Before the final visit, marker 1 causes the next three ticks to remove
one block. Marker 0 postpones the removal by three ticks. The two
counts are back in step at the next 30-tick visit. The marker value
persists even after the difference in counts has disappeared.

The option `--autonomous` uses the pure period-12 left background
with no release command. The marker then selects between first reports
at `30*d+240` and `30*d+243`.

## Release and continuation

The compiled controller sends one common 88-tick command, regardless
of the inputs. For equal counts it transfers the chosen digit from
site 36 to site 2. The instruction already waiting in the left code
can use it immediately. If that instruction is NAND, its other input
is simultaneously visible at site −5.

| Condition | Exact outcome |
| --- | --- |
| `d < r` | First report at `30*d+240+3*(1-a)` |
| `d > r` | First report at `30*r+241` |
| `d = r` | At `30*d+328` the accumulator receives the selected digit |

The [accumulator program](../store/README.md) can use NAND inputs `0` or
`1`, clear `-`, and conditional exit `?`. A final test follows it.
A successful test at index `i` produces the first report one tick
after `30*d+328+100*i`. If no test succeeds, silence is permanent.

For the comparison choose `a=1`, equal counts and `--change j` with
`0 ≤ j ≤ d-6`. The changed site is `1+12*(d-j)` at visit `j`.
Without further instructions, the normal orbit reports exactly if
the final high digit is 1, and the comparison orbit reports exactly
if the original final low digit is 1.

## Verification and limits

Import `Rule30.WatchStaggerCode`. Names below are relative to
`Rule30.Watched.Control.Twelve.Stagger`.

* [WatchStagger](../../../Rule30/WatchStagger.lean) and
  [WatchStaggerSeed](../../../Rule30/WatchStaggerSeed.lean) give eight classes
  of 43-bit words and the three literal inputs.
  [WatchStaggerCount](../../../Rule30/WatchStaggerCount.lean) proves uniqueness
  of the physical block count, `count_step` and `first_report`.
* [WatchStaggerDecoder](../../../Rule30/WatchStaggerDecoder.lean) checks the
  receiver for all eight normal classes and two alternate classes.
  [WatchStaggerProgram](../../../Rule30/WatchStaggerProgram.lean) proves
  `values`, `use` and the next NAND.
  [WatchStaggerSchedule](../../../Rule30/WatchStaggerSchedule.lean) proves
  the first report or permanent silence for the whole program.
* [WatchStaggerChange](../../../Rule30/WatchStaggerChange.lean) proves that a
  switched word enters a closed pair of classes within six crossings.
  [WatchStaggerSwitch](../../../Rule30/WatchStaggerSwitch.lean) proves
  `decisive` for any earlier wait and any remaining count at least six.
  [WatchStaggerCode](../../../Rule30/WatchStaggerCode.lean) gives the finite
  encoding with common periodic tails and phases.

The marker controls the timing of each decrement and a later choice
of operand. The ordinary marker stays fixed across visits, and one
block is spent per full crossing in either case. There is still one
release and a finite initial count. An indefinitely repeated,
data-dependent refill or reversal remains open.
