# Word tests, program loops and a stationary detector

On one Rule 30 board a one-bit register can select how to subtract
from a fresh binary word. A new bit computed from that word goes
straight to the following instruction. Two different installations
give different guarantees.

| Installation | What repeats | What the observer sees |
| --- | --- | --- |
| [Finite program](../../../Rule30/LampStopBorrowTripleStation.lean) | Each instruction runs once | The same 193 stationary sites match once on acceptance and never otherwise |
| [Loop](../../../Rule30/GridRevisitPhaseForkWakeSubtractRoundOrbit.lean) | A fixed nonempty instruction list runs forever | One control cell after each instruction, at known moving positions |

The finite program has a checkerboard western exterior. The loop has
an [ultimately periodic west](../../../Rule30/GridRevisitPhaseForkWakeSubtractRoundWest.lean)
shared by both starting register values for each fixed program. Both
can use a blank east. The loop carries one live bit between laps. Its
word operands repeat. A general computation would need to read and
rewrite an unbounded store and cause a physical halt event without
supplying an end date.

## A five-instruction replay

The command-line tool takes bits **least significant first**. In this
example 0100 denotes two. The first command sets the register to the
answer to a question about that word. Commands with a colon are
four-bit truth tables followed by a literal.

```sh
make orbit_fast
python3 -m research.general.lamp_stop.borrow_chain two=0100 7:1 one=1000 0000 9:1 --stationary
python3 -m research.general.lamp_stop.borrow_chain two=0100 7:1 one=1000 0000 9:1 --stationary --flip 1
python3 -m unittest tests.python.general.test_lamp_stop_borrow_chain
```

The second run is a causal comparison. It flips only site 3877
at tick 78 immediately after reading the first result. All other sites
and the initial row are identical.

| Tick | Register site | Operation just completed | Ordinary | Edited |
| --- | --- | --- | --- | --- |
| 0 | 3939 | Initial control | 1 | 1 |
| 78 | 3877 | Is the word two? | 1 | 1, then changed to 0 |
| 85 | 3870 | NAND with 1 | 0 | 1 |
| 163 | 3808 | Was the control high and the word one? | 0 | 1 |
| 175 | 3796 | Subtract the control from zero and keep the underflow | 0 | 1 |
| 182 | 3789 | XNOR with 1 | 0 | 1 |
| 25,297 | −194 through −2 | Stationary pattern | Absent | Present |

The AVX-512 replay scans every tick through 25,300. The Lean
[ordinary](../../../Rule30/LampStopBorrowTripleStation.lean) and
[intervention](../../../Rule30/LampStopBorrowTripleCompare.lean)
theorems cover every tick, including all later times. A second
ordinary input, `two=1100`, makes the first test false and the last
bit true without edits.

## How a word instruction works

A [twenty-pair reset](../../../Rule30/GridRevisitPhaseForkWakeSubtractSelect.lean)
reads the initial control and selects the three enable bits g, h, r.
All 25 ordered pairs of the settings 000, 100, 010, 001 and 101 are
available. Another instruction selects 111 for either incoming bit.
The board then subtracts g, h and r in succession modulo the word size.
For a word of n digits this uses 10n incoming pairs plus a common
five-pair trailer. Each pair ab represents the digit 2a+b.

The circuit uses nine adjacent pairs on staggered diagonals. A row
of trits describes their effective states, with 2 covering both
10 and 11. These [six states](../../../Rule30/LampStopBorrowTriple.lean)
suffice for all input lengths.

| ghr | Staggered trits | New ghr on 0 | New ghr on 1 |
| --- | --- | --- | --- |
| 111 | 012202021 | 101 | 010 |
| 101 | 020202020 | 100 | 001 |
| 010 | 122012121 | 010 | 000 |
| 100 | 020202121 | 100 | 000 |
| 001 | 122002121 | 001 | 000 |
| 000 | 122002120 | 000 | 000 |

A zero bit supplies `0030300303`, a one supplies `3222013300`,
and the trailer is `03310`. Each packet restores the same interface
with new borrows. For example, an input of two begins with bits 0,1.
Starting at 111, the new states are 101 then 001. All remaining
zeroes leave 001 unchanged.

Take tick zero and site j at the start of the twenty-pair reset.
At input bit i put t = 20 + 10i. The
[readout](../../../Rule30/LampStopBorrowTripleRead.lean) is direct.

| Value | Tick | Site |
| --- | --- | --- |
| First difference | t + 2 | j + 1 − t |
| Second difference | t + 6 | j + 5 − t |
| Complement of third difference | t + 11 | j + 6 − t |

For the final borrows G,H,R use i = n. They appear at offsets
(2,1), (11,4) and (13,4) respectively. The observer can inspect them
for debugging. Execution itself needs none of these observations.

## How the next command receives the answer

A short [selector](../../../Rule30/LampStopBorrowTripleSelect.lean)
clears the pairs before a chosen control site to a known pattern.
Because the state of each earlier pair acts by a permutation of
the incoming pair, the installer can calculate the required
[upstream digits](../../../Rule30/LampStopBorrowTripleWire.lean)
for the next command without knowing the answer.

| Output | Extra digits | Cleared trits | Total ticks | Shift in diagonal intercept |
| --- | --- | --- | --- | --- |
| G | 2 | 12 | 10n + 28 | 4 |
| H | 210 | 20202 | 10n + 33 | 10 |
| R AND NOT G | 12012 | 12121212 | 10n + 38 | 16 |

With all three operations enabled the tests are equality to
zero, one and two respectively. The middle test requires a nonempty
word. Excluding G in the last test handles wraparound even for
zero- and one-bit words. The [arithmetic proof](../../../Rule30/LampStopBorrowTripleTests.lean)
also covers conditional zero and one tests using 000 and 101.
Word instructions can be mixed with the [scalar gates](BORROW.md).
Each [prefix](../../../Rule30/LampStopBorrowTripleChain.lean) of
a finite program ends with the exact remaining operand strip.

A separate [moving detector](../../../Rule30/LampStopBorrowTripleAlarm.lean)
can follow a leading triple test and a scalar program. It keeps the
[30-cell pattern](DRUM.md) on a moving ray and uses a common period-36
background. It gives a repeated indication instead of the single
stationary event of the finite installation above.
