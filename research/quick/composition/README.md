# Two dependent instructions with exactly two reports

Choose a gate G, a gate H and which original input to use again.
Set A and B in cells 2 and 8. The same two 15-cell patterns identify
the first and second answers on every program. **They appear exactly
twice in total over the entire infinite Rule 30 orbit.**

First the cells deliver R = G(A,B). Then the cells deliver H(A,R)
or H(B,R), as selected. All 16 × 16 × 2 choices work for all four
input pairs. The ordinary program requires no changes after tick zero.

## Run a half adder

```sh
make composition_search orbit_fast
python3 -m research quick_composition 6 2 1 1 --use a
python3 -m research quick_composition 6 2 1 1 --use a --replace 1
```

The four bits of a gate number give its truth table, from the least
significant bit up, at index x + 2y. Gate 6 is XOR. Gate 2 tests
x AND NOT y. Since A AND NOT (A XOR B) equals A AND B, the sum bit
becomes a real input to the carry calculation.

| A | B | First report | Sum | Second report | Carry |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 28 | 0 | 156 | 0 |
| 0 | 1 | 20 | 1 | 76 | 0 |
| 1 | 0 | 12 | 1 | 108 | 0 |
| 1 | 1 | 60 | 0 | 140 | 1 |

All four rows use program `25eec94` and cutoff 160. At every site
except 2 and 8 their initial conditions agree.

For 11, the first answer arrives at site 4 at tick 60. Site 2
receives that zero at 64. In a separate run change only that site
to one at 64. This time the carry is zero at tick 92. Both its value
and its arrival date have changed. The proof checks **both possible
values** at this handoff for every program and input. A gate can also
choose to ignore its second input, in which case the second answer
stays the same.

## What the reader sees

Read sites −6 through 8 from left to right.

| Pattern | Output |
| --- | ---: |
| `101010111001011` | 0 |
| `101010111011100` | 1 |

At either pattern, site 4 already holds the output. Four ticks later
it reaches site 2. Eight ticks later sites 1 and 2 both hold it.
These markers distinguish the two useful writes among the other
[transfers](../study_return/README.md). The detector can watch continuously.
There is no table of input-dependent sample times in the initial row.

## How the search becomes a proof

The initial 34-bit word starts at site 1, low bit first.

```text
0x7d | (A << 1) | (B << 7) | (program << 8)
```

A finite [clock patch](../cutoff/README.md) at sites zero and below
encodes the cutoff. The left background alternates forever and the
right background is all zero. The program and cutoff depend only on
G, H and the selected operand. The cutoff is at most 344 ticks.

The [native search](../../../native/composition_search.cpp) examines all 67,108,864
possible 26-bit programs. Each AVX-512 vector carries eight complete
assignments of A, B and the bit at the handoff. A candidate fails if
any case reports a third time before the last case has reported twice.
When all eight have finished, each label stream must implement the
requested truth tables. The next possible label is eight ticks away.
The compiler stops the clock four ticks after the last second report.
The stored table chooses the earliest such cutoff, breaking ties by
the smaller program. The search also supports AVX2 and scalar execution.

```sh
python3 -m research quick_composition --search
python3 -m research quick_composition --check
lake build Rule30.QuickComposition
```

The replay checks 2,048 ordinary rows and 2,048 comparisons through
the [independent physical runner](../../../native/orbit_fast.cpp). Lean verifies the
whole trace, including infinite silence afterward.

| Proof | Guarantee |
| --- | --- |
| [QuickLabel](../../../Rule30/QuickLabel.lean) | The two patterns identify transfers, with the reported bit in site 4. |
| [QuickLog](../../../Rule30/QuickLog.lean) | A log contains all marked rounds in the interval, in order. |
| [QuickLabelCode](../../../Rule30/QuickLabelCode.lean) | All 4,096 cases pass the kernel check. |
| [QuickReport](../../../Rule30/QuickReport.lean) | The physical patterns correspond exactly to the log and both copies arrive. |
| [QuickDependent](../../../Rule30/QuickDependent.lean) | The ordinary orbit reports twice and the modified continuation reports once. |
| [QuickComposition](../../../Rule30/QuickComposition.lean) | The complete theorem, data isolation and encoding between fixed tails. |

## The universality gap

The cutoff is supplied by the program. It silences the two detectors
while the automaton keeps evolving. The proof supplies a two-gate
computation with a verified intermediate operand. It leaves open how
to renew the operation indefinitely, use growing storage, and make
the final report depend on termination of an arbitrary computation.
