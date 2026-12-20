# Compare, accumulate, then branch on the result

A five-rule Bobbin run can compare two arbitrarily long finite words,
update an independent register at each match and select a binary
program from the resulting count. The whole computation runs from one
initial tape. No bits are inserted later.

The [comparison with a continuation](Compare.md) invokes a chosen
program when the words match. The new construction lets the running
machine decide which continuation to invoke by **reading a value it
has just accumulated**.

## Three input sections

```text
left word x          initial count n          right word y with weights
     ↓                      ↓                             ↓
[ left stack ]          [ 0 ··· 0 ]          [ right stack and code ]
```

The zeros in the register are high bits at position zero modulo five.
Each is encoded as the five binary cells `10000`. An independent
encoder produces each section. The right side associates an arbitrary
natural weight with each of its bits.

If x and y match, the register contains n plus the sum of the weights.
At the first disagreement a smaller x enters a permanent cyclic regime
and a larger x enters a permanent growth regime. Either way the source
survives forever. A length difference counts as a disagreement if all
earlier bits match.

For equal inputs, the total can drive three different operations.

* Release a source state with the resulting population between any two
  chosen words at any write cursor.
* Start another comparison with that population already in its register.
* Transfer the population to the three-way arithmetic machine. Totals
  with low base-five digits 3, 1 and 4 can dispatch three arbitrary
  binary programs. The terminal dispatch currently has no guarantee
  for the other two residues.

[Weighted.gate, follows and twice](../../../Rule30/BobbinLogicReturnWeightedSource.lean)
check delivery and reuse.
[Weighted.instruction, chooseRaw and chooseHalt](../../../Rule30/BobbinLogicReturnWeightedRead.lean)
check the arithmetic and the terminal dispatch. The successful binary
run joins the selected program after that program's first sweep, then
every raw bit and command phase agrees.

## Trace

Compare `101` with `101` and weights 3, 2, 1. Start at n = 3.

| Step | Left | Right | Deposit | Register after the step |
| --- | --- | --- | ---: | ---: |
| First | 1 | 1 | 3 | 6 |
| Second | 0 | 0 | 2 | 8 |
| Third | 1 | 1 | 1 | 9 |

The register contains nine units, so the reader takes the branch for
remainder 4. It runs `101101` and reaches exactly `1000001000010000`
at command phase 1. Change only the independently loaded initial count
to exercise all three branches.

| Initial count | Total | Remainder | Selected program |
| ---: | ---: | ---: | --- |
| 0 | 6 | 1 | `000` |
| 2 | 8 | 3 | `1` |
| 3 | 9 | 4 | `101101` |

The complete example with n = 3 takes 148 sweeps to join its target.
The initial tape has 2,171,421,940,882,507,129,567,997,178,414,312 bits.
Shared substrings keep the binary replay practical.

## Four sweeps per symbol

Each data bit has a preceding framing symbol and each word has a
terminator. A complete length-k match therefore needs 8k + 4 sweeps,
followed by one to deliver the result. Framing and termination add
zero weight.

One matched symbol and its weight m occupy two pairs of sweeps. In the
table, each two-digit history gives the cursor entering the register
on the two successive sweeps. Register letters are high-bit residues.

| Matched symbol | First history | Intermediate register | Second history | Final register |
| --- | --- | --- | --- | --- |
| 0 | `00` | 0 repeated n times | `24` | 0 repeated n + m times |
| 1 | `02` | 2 repeated n times | `40` | 0 repeated n + m times |

The interior register passes each specified cursor without changing
it. The two boundary packets of a matching pair cause the next pair of
sweeps to restore the register and contribute the deposit. A mismatch
moves the outgoing cursor to 0 or 4. The remaining hidden operands use
restricted alphabets, so either mismatch locks permanently, even if
the tails contain arbitrary later code.

The [first pair](../../../Rule30/BobbinLogicReturnWeighted.lean),
[restoration](../../../Rule30/BobbinLogicReturnWeightedAdd.lean),
[mismatch proof](../../../Rule30/BobbinLogicReturnWeightedLock.lean)
and [full pass](../../../Rule30/BobbinLogicReturnWeightedRun.lean)
are separate Lean checks.

## What remains

Each operation consumes two input symbols. The input length can be
arbitrarily large and each deposit updates a live register, but the
available comparison symbols and the right-side code are finite.
Regenerating control for an unbounded computation is still open. The
proof concerns the five-appendant binary source. It does not establish
universality or a universal physical Rule 30 alarm.

## Reproduce

```sh
lake build Rule30.BobbinLogicReturnWeightedRead
python -m unittest tests.python.bobbin.test_bobbin_logic_return_weighted
python -m research.bobbin.logic_return.bobbin_logic_return_weighted 101 101 3 2 1 --initial 3
python -m research.bobbin.logic_return.bobbin_logic_return_weighted 101 101 3 2 1 --initial 3 --launch
```
