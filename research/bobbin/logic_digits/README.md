# Whole-queue simulation at 110 sweeps per command

Give the [original five-rule queue](../../forward_loom_bobbin/fifo/README.md)
any binary cyclic tag table P and a finite command budget k.
One fixed template for P and k works on **every finite initial word w**.
At sweep 2 + 110j, for each j from zero through k, a fixed prefix
and two self-delimited unary registers identify the entire source
queue after j commands. The rest of the tape contains the actual
next program and copies of its current operands.

The five-rule tape empties exactly when P emptied by command k.
One final block of 110 sweeps tests the generated state. If the
test fails the number of high positions then increases by one every
three sweeps. There is no later intervention or data-dependent timing
input.

[Quinary.faithful, bounded and growth](../../../Rule30/BobbinLogicDigitsSource.lean)
prove these statements. The command budget counts binary tag commands,
including zero commands. The five-rule clock counts sweeps, each
consuming the tape present at its start. A sweep can involve enormous
numbers of raw binary commands.

**The budget is essential.** The installation is finite for each k
and changes with k. This is a bounded simulation, with exponential
unary inputs and repeated control words. It gives neither an unbounded
compiler on one five-rule tape nor a physical Rule 30 alarm.

## Two registers

In the residue FIFO, each digit is the absolute position of a high
modulo five. A zero residue is a real high command at phase zero.
Write the source queue from the head as bits b₀,…,bₙ₋₁. Store

    X = 1 + b₀ + 5 b₁ + … + 5^(n−1) bₙ₋₁ + 2·5^n
    Y = 5^n

The marker two makes the empty queue unambiguous. X modulo five
equals 1 on a zero head, 2 on a one head and 3 on an empty tape.
At every return the ordered highs begin with a [fixed word](../../../Rule30/BobbinLogicDigitsHeader.lean)
followed by X zeros, five threes, Y zeros and five threes. The display
copy clears on the next transition. Other copies of the same two
registers perform all the arithmetic that generates the next display
and program. The encoder has no per-command values to supply.

For the current appendant a define C = X(a) − 3 and B = 5^length(a).
The [queue identities](../../../Rule30/BobbinLogicDigits.lean)
give the following updates. Both right-hand sides always divide
exactly by five.

| Source state | 5X′ | 5Y′ |
| --- | --- | --- |
| Zero head | X + 4 | Y |
| One head | X + CY + 3 | BY |
| Empty | X + 12 | Y + 4 |

For example, on the table `(10, ε)`, start with one high. The
first command pops that high and writes 10. The second pops a high
and writes the empty word. The third skips the zero.

| Source commands elapsed | Source queue | X | Y | Five-rule sweeps |
| --- | --- | --- | --- | --- |
| 0 | 1 | 12 | 5 | 2 |
| 1 | 10 | 52 | 25 | 112 |
| 2 | 0 | 11 | 5 | 222 |
| 3 | ε | 3 | 1 | 332 |

## What writes the next queue?

The five appendants are `10000, 00100, 01000, 0, 00110`.
The [template](../../../Rule30/BobbinLogicDigitsWord.lean) has literal
words, copies of X or Y as zero-residue runs, and concatenation.
Only these two operand fields depend on the initial word.
Each return regenerates the full template for the remaining commands.

* **36 sweeps.** A copy of X becomes a train of threes. The
  [five-way selector](../logic_dial/README.md) uses that train
  to deliver any fixed program associated with the current residue.
* **38 sweeps.** On either side of a copy of Y, the selected
  programs now make it persist or disappear. Concatenating these
  [conditional copies](../../../Rule30/BobbinLogicDigitsAffine.lean)
  forms CY or BY, with separate programs contributing the constants.
  The first register also includes a preserved X.
* **36 sweeps.** The [division route](../../../Rule30/BobbinLogicDigitsStep.lean)
  produces one zero residue for every five input zeros. The boundary
  phases agree on each group of five. Each input field of the next
  template is produced independently and in parallel. Literal words
  use the [Drift](../../forward_loom_bobbin/drift/README.md) delay.

[Quinary.step](../../../Rule30/BobbinLogicDigitsRun.lean)
assembles the exact next program from these components. The number
of sweeps stays fixed while the number of copies depends on the
remaining program. Choosing the appendant uses the command index.
The source tape itself determines whether it is appended.

## Uniform limits

The [size proof](../../../Rule30/BobbinLogicDigitsCost.lean)
gives an exact formula for the binary input length L using the numbers
of literal, X and Y positions in the template. In particular,

    L ≥ 30·5^(k + length(w)) + 16.

The [elapsed command bound](../../../Rule30/BobbinLogicDigitsClock.lean)
is also exponential. At milestone j the next 110-sweep interval
uses at least 5 raised to the sum of k−j and the current source length
in raw binary commands.

Conversely, [Quinary.uniform](../../../Rule30/BobbinLogicDigitsDeadline.lean)
gives a polynomial decision procedure on this entire family, with
no labels identifying P, k or w. If a compiled tape ever empties, it
has emptied by raw command L^49. Each old high generates at most two
new highs, so the cost through the terminal check and final zero tail
is at most 5·2^(112+110k)·L. Use 2^110 ≤ 5^48 and the input bound.
This cutoff pertains only to these compiled tapes.

The [eight-phase specialization](../../../Rule30/BobbinLogicDigitsFixed.lean)
uses the actual fixed universal table and the original CM2 encoding.
A two-counter instance halts exactly when **some choice of k**
makes its five-rule installation drain. Here k counts commands
of the eight-phase interpreter, not two-counter steps. No single
computable choice of a sufficient budget for every halting instance
is supplied.

## Replay

The [binary simulator](bobbin_logic_digits.py) stores repeated words
by shared concatenation nodes. It advances each raw bit using the
five appendants. It reads the two registers only at the fixed
checkpoints. The input compiler uses P, k and the two initial
registers. It never runs the source trajectory.

```sh
python -m research.bobbin.logic_digits.bobbin_logic_digits --budget 1
python -m research.bobbin.logic_digits.bobbin_logic_digits --budget 3
python -m unittest tests.python.bobbin.test_bobbin_logic_digits
lake build Rule30.BobbinLogicDigitsFixed Rule30.BobbinLogicDigitsDeadline
```

The first example returns 10 and continues growing. The second
replays the whole table above and drains. The three-command input
would occupy 31,618,666,149,458,768,386,108,557,559,008,646,786
bits if expanded. Its largest binary concatenation graph on any sweep
had 164,735 nodes. Compiling and replaying it required several GB of
working memory in the Python implementation.
