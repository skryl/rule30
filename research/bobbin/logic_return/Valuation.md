# Reading the first nonzero digit of an exponent

The [three-way five-appendant source](Trio.md) can decide a new
family of unary promise problems. Choose a maximum number of calls
in advance and install a single program. The program receives only
the number of repeated copies of the block `0013223`. It uses
two modes and a low-digit test. It halts by source exhaustion for
one answer and stays live forever for the other.

The [finite-state lower bound](../../../Rule30/BobbinLogicReturnValuationDFA.lean)
is unconditional for this family. For any s, choose a budget of
6s+2 calls. No s-state deterministic finite automaton reading the
literal binary initial tape can correctly predict exhaustion on all
promised exponents at most 5s. The program can depend on s.
Finding a **single reusable pair of controllers** for all s is open.
Neither result supplies a Rule 30 alarm or a proof of universality.

## Program

Write the positive exponent k as `5^t · u`, where u is indivisible
by five. Inputs here promise that u ends in 1 or 3 in base five.
Load `N = 5^k + 3` copies, followed by the compiled program.
The control has no stored k or t. At each call write `N = 5x+r`.

| Mode | r | Next population | Next mode or outcome |
| --- | ---: | --- | --- |
| Scale | 3 | 6x+3 | Scale |
| Scale | 4 | x+3 | Strip |
| Strip | 3 | x+3 | Strip |
| Strip | 4 | 0 | Exhaust the source |
| Strip | 1 | 0 | Preserve one high forever |

The unused Scale arm for digit 1 is an identity. Each possible
initial depth d yields one common controller, independent of N.
The [proof of execution](../../../Rule30/BobbinLogicReturnValuationProgram.lean)
covers every promised k with k+t+2 ≤ d. The physical source compiler
used in that proof is the [terminal branch
compiler](../../../Rule30/BobbinLogicTailTrioEnd.lean) for the five
binary appendants.

For k = 5, the source needs eight calls. Six Scale calls of 116
sweeps and two Strip calls of 98 sweeps give the following trace.

```text
Scale     3128 → 3753 → 4503 → 5403 → 6483 → 7779
Strip                                       → 1558 → 314 → exhaust
```

For k = 3, the counts instead run through 128, 153, 183, 219 and 46.
The final residue 1 selects a live high. Both inputs fit the same
depth-eight controller.

## Why the digit survives

After j scaling steps the population is
`6^j · 5^(k−j) + 3`. The first k steps see low digit 3.
The result `6^k + 3` has low digit 4. Switching to Strip leaves
`(6^k−1)/5 + 3`. The [arithmetic
lemma](../../../Rule30/BobbinLogicReturnValuation.lean) gives

```text
6^(5^t · u) = 1 + 5 · 5^t · (u + 5v)
```

for some natural v. The proof expands a fifth power and then
inducts on u. Thus t more occurrences of the low digit 3 remove
exactly the trailing zeroes in the quotient. The next low digit
is 4 if u ends in 1, and 1 if u ends in 3. No exact zero test,
external comparison or runtime instruction change is involved.

## Why finite state is insufficient

Any eventual period p can be defeated. First remove powers of
five from p by sampling every fifth exponent. When p is coprime
to five, a positive multiple of p among p, 2p, 3p and 4p changes
a low 1 to a low 3. This produces two promised exponents in the
same period class requiring opposite answers. The
[separation proof](../../../Rule30/BobbinLogicReturnValuationSeparate.lean)
works even when behavior on every other exponent is unspecified.

For the explicit s-state bound, imagine reading the repeated
35-bit blocks before the final three blocks and the common program.
At two of the first s+1 counts `5^i` and `5^j`, a deterministic
automaton must be in the same state. Equality survives multiplication
of both counts by any power of five, then reading the same suffix.
Consequently the answers it predicts have period j−i past exponent
i. The constructive collision above occurs by exponent 5s.
Every exponent in this range needs at most s Strip repetitions,
so the budget 6s+2 suffices.

## Remaining return equations

[Valuation.Recurs](../../../Rule30/BobbinLogicReturnValuationDriver.lean)
requires two controller words which realize the five rows of the
table at arbitrary quotient sizes. It allows a different duration
per input. The stronger `Fits` condition reduces the problem to
five word checks along the known cursor paths. A solution would
yield one common initial suffix defeating every finite automaton
on this promise. Solving that condition would still leave general
program simulation and an intrinsic Rule 30 halt signal open.

## Reproduction

```sh
lake build Rule30.BobbinLogicReturnValuationDFA
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_valuation
python3 -m research.bobbin.logic_return.bobbin_logic_return_valuation --exponent 5 --check-calls
```

The Python trace evaluates the two-mode program. The optional
`--check-calls` replays each call separately with a short fallback
continuation. Lean verifies the entire compiled binary-source
execution on one run for every promised input within budget.

For a complete single-run binary replay, use `--exponent 1 --binary-depth 3`.
The shared representation used about 450 MB here. It processed
92,922,324,150,133,527,230 commands from 32,058,160,563,279,010,105
initial bits in 330 full sweeps and checked that a final sweep
exhausts the source. Memory use grows rapidly for larger depths.
