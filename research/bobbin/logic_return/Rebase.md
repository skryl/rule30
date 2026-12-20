# Reading valuation parity with two active digits

A single population of the five-rule Bobbin source can select the next
instruction and supply its operand. There is no separately initialized
selector bit. [The quotient reader](../../../Rule30/BobbinLogicTailResonanceQuotientCycle.lean)
takes a population of size 5n or 5n+1, chooses the corresponding
instruction and preserves n for the new register. The program below
uses three control states, two possible remainders and a single copy
of the input.

**The controller is finite and unrolled.** This result concerns
exhaustion of a binary cyclic-tag source. An indefinitely reusable
controller and a physical Rule 30 alarm remain open.

## A live program

For an exponent k = 5^t (5z+1), load 5^k copies of the six-high word
`300000`. Each digit gives the absolute position modulo five of a high.
Each copy occupies 30 binary slots. The controller precedes them.
It is identical for all inputs with the same depth bound.

At each step the source tests the current count modulo five.

| State | Current count | Next count | Next state or action |
|---|---:|---:|---|
| Scale | 5n | 6n | Scale |
| Scale | 5n+1 | n | Even |
| Even | 5n | n | Odd |
| Odd | 5n | n | Even |
| Even | 5n+1 | 0 | Exhaust |
| Odd | 5n+1 | 0 | Keep one high at phase zero forever |

After k multiplications the population is 6^k. The
[exponent lemma](../../../Rule30/BobbinLogicReturnValuation.lean)
gives 6^k = 1 + 5 · 5^t · (5v+1) for some v. This accounts for
the first low one, then t low zeros, then a second low one.
The two strip states therefore give the parity of t. The
[arithmetic proof](../../../Rule30/BobbinLogicReturnRebaseParity.lean)
establishes this whenever the available depth is at least k+t+2.
Other remainders lie outside the input promise.

For k = 5 the register evolves as follows.

```text
Scale  3125 → 3750 → 4500 → 5400 → 6480 → 7776
Even   1555
Odd    311 → one self-preserving high
```

## Why a count can pass through multiple instructions

[Rebase.shift](../../../Rule30/BobbinLogicReturnRebase.lean) moves a
timer from the rear of the queue to its front. A one-sweep preimage
at the front compensates for the changed order. Once the timer
vanishes, one more sweep makes the two states exactly equal.

Each instruction can then turn the retained n twos into the next
charged register. For example, phases `334432444140` send one 2 to
`223000` and preserve every entering phase. This output and `300000`
behave identically on the next sweep, at **every** cursor. The same
statement holds inside a longer word. [RebaseScale](../../../Rule30/BobbinLogicReturnRebaseScale.lean)
gives six choices, multiplying by 1 through 6. The two used here take
12 and 38 sweeps respectively.

[Parity.signal and completed](../../../Rule30/BobbinLogicReturnRebaseTime.lean)
show that the cursor one sweep into each call is 4 plus the live
population modulo five and locate the exact terminal state at
75k + 49t + 124 sweeps. [Parity.bounded](../../../Rule30/BobbinLogicReturnRebaseProgram.lean)
gives the all-time equivalence between source exhaustion and even t.

## Computational scope

For every s, one program of depth 7s+2 defeats every s-state deterministic
finite automaton attempting to predict exhaustion on the literal
inputs with promised k at most 6s. The [state bound](../../../Rule30/BobbinLogicReturnRebaseBound.lean)
uses a collision of automaton states after the repeated input blocks.
This induces a period in the exponent. Removing factors of five
from the period flips both answers together. A period coprime to
five then connects an odd and an even promised exponent. A **single**
program covering every state bound would require reusable controls.

The [binary replay](bobbin_logic_return_rebase.py) shares repeated
strings and executes the five actual appendants. It observes each
selector only to locate the next measurement. It never feeds that
value back into the queue.

| Depth | Population | Observed low digits | Sweeps | Outcome |
|---:|---:|---|---:|---|
| 3 | 5 | `011` | 199 | Exhaust |
| 8 | 3125 | `00000101` | 548 | Keep one high |

The depth-eight run starts from 4,904,145,510,096,529,737,394,177,134,879,465,046,802,145
binary positions. Large literal programs are a cost of this particular
finite compilation. The depth-eight replay can take about a minute
and several hundred megabytes.

```sh
lake build Rule30.BobbinLogicReturnRebaseTime
python -m unittest tests.python.bobbin.test_bobbin_logic_return_rebase
python -m research.bobbin.logic_return.bobbin_logic_return_rebase 3 5
python -m research.bobbin.logic_return.bobbin_logic_return_rebase 8 3125
```

## Can a positive offset make the controller reusable?

Consider a fixed controller C followed by N copies of a fixed population
unit A. A proposed return maps 5n to mn+d for every n, with **m and d
positive**. Compare the high-position states one sweep into each call.
The return must advance the source by at least one sweep. Allow a
different return time for every population and arbitrary intermediate
cursors. The test below does not assume a particular compiler.

After one sweep with no population, let q be the cursor and V the word.
Sending one unit at q adds s to the cursor and emits W. Assume s is
nonzero modulo five and W is nonempty. Then N copies add Ns to the
cursor and emit the concatenation

```text
W, W+s, W+2s, …, W+(N−1)s
```

Each addition translates every digit modulo five. The
[normalization and extraction lemmas](../../../Rule30/BobbinLogicReturnRebaseOffset.lean)
give a finite necessary test using just the inputs 0 and 5.

1. Starting from (q,V), look for the identical prefix V followed by
   d translated blocks. For each divisor d of the extra length the
   first block determines W. Check all four possible s.
2. Use this inferred W to attach five blocks to V. Advance that state
   independently. A returning word must have the same prefix V and
   strictly more than d translated blocks. The excess fixes m.

[The native enumeration](rebase_offset.cpp) scanned all 12,207,030
cursor and word pairs with V of length at most nine, allowing 1 through
87 sweeps independently for each input. It tested 535 possible first
returns and found **zero** that also pass the second test. The raw
controller, unit length, offset and multiplier had no separate size
limit. The program aborts if its buffer fills. This run completed.

The scan is a computational result. Lean proves the necessary conditions,
and a [separate scalar replay](../../../tests/python/bobbin/test_bobbin_logic_return_rebase_offset.py)
checks the enumeration at small bounds. Larger normalized controllers,
longer returns, zero offsets, multiple control states and encodings
with a persistent suffix are outside this exclusion.

```sh
lake build Rule30.BobbinLogicReturnRebaseOffset
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/rebase_offset.cpp -o /tmp/rebase-offset
/tmp/rebase-offset 9 87
python -m unittest tests.python.bobbin.test_bobbin_logic_return_rebase_offset
```
