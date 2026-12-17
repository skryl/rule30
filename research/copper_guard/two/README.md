# One capture time for a generated OR

Every finite input is encoded into one Rule 30 row. Watch only
sites **0 and 1** on every tick. Their first **01** reports a halt.
The report can also be read as a broken thirteen-tick rhythm at
site zero. On the nonhalting branch there is no report at any time.

The cyclic program is fixed at two appendants, **11** then **00**.
For each input width a single ray, sender site and capture tick
work for every bit assignment. The initial patch can change with
the input. Its position, length and two exteriors are fixed across
the width. The left exterior has period 533 and the right is blank.

## The actual generated command

Start with each bit followed by zero and finish with 01. Before
this step the compiler may repeat the entire input at positions
chosen by one fixed mask, using equal-length zero blocks elsewhere.
A nonzero mask preserves the OR and the empty input is padded to
one zero. The [mask search](../../../Rule30/CopperGuardTwoPlan.lean) uses
only the width and raw taps of the bare Queue.

Each pair b0 consumes two commands, adding 11 if b is high. The
last 01 adds 00. Once the original tape has been consumed the
remaining tape is exactly

```text
(11 repeated h times) 00
```

where h counts the high bits in the masked input. In both cases
there is now a generated head, which is the OR of the original
bits. If it is zero the next two commands drain the tape. Otherwise
every aligned 11 appends 1100 and every 00 disappears. Some 11
survives at every pair boundary and the tape never empties.

The actual [move durations](../../../Rule30/CopperGuardTwoStep.lean) are
unique on the mounted [Queue](../../compass_queue/overview/README.md). The
[simulation](../../../Rule30/CopperGuardTwoSim.lean) follows those durations
through the last command or forever, excluding a report during
every nonhalting step. This simulation covers the two-rule
program on the given family of initial tapes.

## A common physical capture

Let n be the number of masked bits, j = 3(2n + 2) and k = j + 1.
A strobe is 16,384 ordinary ticks. If the fully generated tape
arrives at strobe a, the raw signal at tap k is the **complement**
of the generated head at strobe a + 2^j. It is the head itself
2^k strobes later. The arrival a can differ between inputs.

The [common-date proof](../../../Rule30/CopperGuardTwoMask.lean) uses the
[Queue mask argument](../../compass_queue/mask/README.md). A block contributes
a weighted launch difference in base 8 with a zero after every
digit. Multiplication by the mask in base 8^(2m), for logical
width m, yields a single progression of possible launch offsets.
The isolation theorem supplies a mask and phase that separate zero
from every positive offset. Another half-period gives the required
polarity. The search starts late enough for every generated read.

Write T for the resulting capture tick. In the normalized row the
ray is **40T + 72 + t** at tick t. It supplies the OR at site
**41T + 72** at tick T. The [mount](../../../Rule30/CopperGuardTwoBoard.lean)
changes no value on or east of this moving ray. At capture the
whole region strictly west of the bit is the same for the width.
The [receiver](../../../Rule30/CopperGuardTwoAlarm.lean) fires on low, with
first 01 at T + 72 + 129(T + 1). Nothing selects ticks to inspect.

A diagnostic flip anywhere on that ray through T reverses the
captured value. A single flip **at T** also reverses the all-time
broken-clock verdict including the prehistory. The earlier flips
may disturb the sender body, so the all-time diagnostic is only
claimed at capture. Clean executions use no edits.
[Physical coordinates and intervention theorems](../../../Rule30/CopperGuardTwoResult.lean).

## Numerical check

At width two, a single copy suffices. The raw ray before translation
is −72. The full retained-strip period is 1,048,576 strobes. A common
capture occurs at strobe 68,720,263,181, tick 1,125,912,791,957,504.

| Input | Initial tape | Generated tape | First generated test, strobes | Raw capture |
|---|---|---|---:|---:|
| 00 | 000001 | 00 | 9,746,139 | 0 |
| 01 | 001001 | 1100 | 618,444,379 | 1 |
| 10 | 100001 | 1100 | 618,444,505 | 1 |
| 11 | 101001 | 111100 | 39,575,139,929 | 1 |

The native runner advances the exact retained strip through
17,179,869,184 ticks and checks its return and half-period flip.
Python checks the first 128 strobes against the independent orbit
runner and uses the established period for the larger dates. This
finite replay covers the upper signal. The infinite sender and
stationary alarm conclusions come from the Lean proofs.

```sh
g++ -std=c++17 -O3 native/copper_guard_two.cpp -o /tmp/copper_guard_two
python3 -m research copper_guard_two 2 /tmp/copper_guard_two
lake build Rule30.CopperGuardTwoResult
```

## Remaining gap

The mask and capture time are chosen in advance for a decidable
family. The lower sender preparation depends on the original row.
An arbitrary cyclic tag computation still needs a way to launch
a report at an unknown time from a genuine terminal command.
