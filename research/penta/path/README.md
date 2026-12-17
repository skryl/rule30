# A fixed observation path exposes a limitation of the five-phase reader

Lean proves that a single preassigned trajectory can record the exact
[Pulse reports](../tempo/README.md) on one Rule 30 orbit for each program
and input. The probe moves east by zero or one cell each tick. Even
the list of ticks to record is the same for all inputs. A cofinal
subsequence of *selected* reports suffices to recognize CM2 halting.

**The selection carries the answer.** [Arithmetic](../../../Rule30/PentaPathArithmetic.lean)
shows that erasing every orbit query from the existing Penta observer
leaves all its decisions unchanged. This covers the live five-phase
machine, arbitrary binary cyclic tag tables and the empty tests of the
earlier draining construction. Rule 30 universality remains open.

## Where the queue lives in the reader

Write E for the reader's elapsed register immediately before command n.
For the current binary tape v the proved invariant is

```text
E = 8^n (1 + body(v))
body([]) = 0
body(b :: tail) = 4 + 2b + 8 body(tail)
```

At any fixed n, two elapsed registers are equal exactly when their
current tapes are equal. This holds across different source programs,
histories and initial lengths. The base-eight digit at position n
already supplies the two observations.

| Digit | Head high | Empty at any retry |
| --- | --- | --- |
| 1 | no | yes |
| 5 | no | no |
| 7 | yes | no |

The proof `replaceClock` substitutes these two tests at every step.
It keeps the original table, the two registers and their updates.
`arithmeticOnly` proves that this arithmetic predicts every physical
answer including all retries after exhaustion. The head and empty
probes have genuine physical values. Selecting these probes has
already performed the same computation.


## One path, after the original signal

Translate the unedited literal row west by H cells. Here P = 2^a
is its board period, M is the largest appendant length, and w is the
initial tape. Both tails are blank.

```text
H = a + 3 |w| + 3 M + 10
B(d) = 2^(d²)
x(0) = 0
x(t) = t - d             for B(d) ≤ t < B(d+1)
```

The probe pauses on entering each B(d) for positive d. The
[escape bound](../pulse_escape/README.md) explains why reaching the
original moving rays requires such a fast probe. Record only

```text
B(d) + 1
B(d) + 1 + 2^e           for all e from 0 through d²−1.
```

These are d²+1 readings per level. The times and locations are
independent even of input length, header and source table. The
initial translation uses lengths, with no lookahead into a run.

For command n let d be H plus the depth of its head tap, and let
Q = P · 2^(3n+1). The [budget](../../../Rule30/PentaPathEmission.lean)
bounds the entire queue by the initial length plus nM and uses this
to show that the authentic head contact comes strictly before B(d).
Both B(d)+1 and B(d)+Q+1 fall in the same block. Each subsequent
command uses a strictly deeper block. [Retry](../../../Rule30/PentaPathRetry.lean)
proves the selected reading is on the original translated moving ray
after a positive whole number of periods of length 2Q.


## Why a timing change alone fails

On this tap, the voltage at time 1 + kQ is exactly k modulo two.
This holds for every program, tape and command. So the two scheduled
candidates always read **0 followed by 1**, even on a nonhalting run.
The elapsed register tells the [reader](../../../Rule30/PentaPathReader.lean)
which candidate is the authentic retry. The public log includes other
cells. This obstruction concerns the aligned carrier positions and
does not rule out signals elsewhere.

[Universal](../../../Rule30/PentaPathUniversal.lean) proves all of the following
for the fixed five-phase source on a single shifted literal seed.

* `visits` and `later` certify the logged reports and strict order.
* `detects` and `persistent` give cofinal and permanent halt reporting
  with the external selector. `decoys` exhibits arbitrarily late false
  highs and lows if one just searches the log for a value.
* `noVisitsRequired` gives the same result when only the external
  choices drive the reader. This is the computation still to move
  into a physical mechanism.

## Checks

```sh
lake build Rule30.PentaPathArithmetic
python -m research penta_path --last 6
python -m unittest discover -s tests -p test_penta_path.py -v
```

The replay uses [native/penta_taps.cpp](../../../native/penta_taps.cpp) on five short-header
inputs, with four choices of the fifth appendant in the external reader.
The native runner computes the relevant periodic residues directly.
The replay uses those residues at the giant scan times by modular
arithmetic. It does not simulate every intervening tick. For initial
digit 4, fifth payloads 3 and 0 have the same two exposures at command
5, but select opposite values after all original bits are consumed.
