# A balanced register with a one-bit switch

A single binary control bit can complement every bit in a word of arbitrary
finite length. Before decoding, the original five-appendant Bobbin source
rewrites the data into triples. Both control values produce **exactly the
same sequence of high residues** at this checkpoint. The choice between
keeping and complementing the data is then held in the write position.

These are sweeps of the cyclic tag source. A sweep consumes all the bits
present at its start. The source runs without outside updates. The construction
uses up the frames around its input bits. Regenerating those frames and
connecting this mechanism to an intrinsic Rule 30 alarm remain open.

## The run

The notation below gives positions of high bits modulo five. A data bit is
one high at 0 or 2. Its two settings therefore differ in two raw cells.
The control, located after the data, is a single raw cell.

| Sweep | Data zero | Data one | Write position | High residues following the data |
| --- | --- | --- | --- | --- |
| Initial | 0 and a spacer | 2 and the same spacer | 1 | Mode and timing words |
| 22 | 022 | 220 | Control bit | 357 common marks |
| 38, control 0 | 0 | 2 | 0 | 202 marks |
| 38, control 1 | 2 | 0 | 0 | 371 marks |

At sweep 22 no spacer separates the triples. The two triples have equal
populations. Their order is the only information about the input bit.
At sweep 38 the output is a prefix followed by a known word. The latter
depends only on the control. It is still present and can affect later
sweeps.

[Balance.actual](../../../Rule30/BobbinLogicReturnSubstBalanceTerminal.lean)
checks the full output, both terminal words and the next binary queue. For
input `0110100`, the two installations each occupy 257,811 bits.

| Control | Commands through sweep 22 | Commands through sweep 38 | Data after sweep 38 |
| --- | ---: | ---: | --- |
| 0 | 3,328,960 | 3,356,715 | 0110100 |
| 1 | 3,329,065 | 3,361,895 | 1001011 |

## How the control works

A history lists the write position entering one segment on each sweep.
The [writer](../../../Rule30/BobbinLogicReturnSubstBalanceWriter.lean)
uses `1423213122032003130140`. The single high at 0 or 2 produces the
entire triple, with the same exit history `1423214142042023101110` in
both cases. A fixed spacer restores the entering history and vanishes.
Consequently any number of these cells can be concatenated.

The [mode bit](../../../Rule30/BobbinLogicReturnSubstBalanceSlot.lean)
lies between two timing words. If set, its mark waits at residue 1 for
twenty sweeps, changes to 3, then vanishes and advances the write position.
The terminal to the left of the bit has already been written in both modes.

The [terminal](../../../Rule30/BobbinLogicReturnSubstBalanceControl.lean)
drives `0440000444444410` or `1044444444332140` from that point. Each
triple passes either history unchanged to the next triple. The first
history recovers the two original marks. The second exchanges them.
The existence proof uses the general five-way phase compiler. A separate
finite certificate checks the 357-mark example directly. It was found by
matching short paths on both modes, then correcting successive coordinates
with words that preserve all the earlier ones.

There is also a [finite scripted version](../../../Rule30/BobbinLogicReturnSubstBalanceCycle.lean).
Its commands are fixed before the data arrive. It passes each previous
output into the next round, with an arbitrary chosen continuation and no
extra residue at the end. With script `1101` the seven-bit example above
takes 152 sweeps and 8,048,296,019 commands. Each additional pass requires
a further layer of initial spacing.

## Why these data edits and this duration

Inserting any block between two unchanged flanks cannot yield distinct
equal-length outputs if both boundary histories must match. The phase
action of the suffix is a permutation, so the new block must restore the
phase history seen by the suffix. Its only effect on the final word is
then an insertion. This proves that an optional single high cannot write
the two triples in that setting. The mode bit is free to change the exit
history, which is exactly how it works.

For relocation of one mark between 0 and 2, the 22 sweeps are optimal
under the shared boundary conditions. [Balance.cut](../../../Rule30/BobbinLogicReturnSubstBalanceCut.lean)
reduces any common flanks to the bare mark transfer. Since the triples
have different first and last digits, neither common flank can contribute
a final mark. The interior histories are still common.

The [native search](subst_balance_search.cpp) checks the finite minimum.
It starts after the first sweep with the pair 0,1 up to a common translation.
It tries all five translations at every step. Exits match exactly when the
counts of 3 agree modulo five. A prefix or suffix relation persists on
subsequent shared histories and cannot give these targets. The cache checks
whole words for equality. There is no intermediate width limit. The
minimum uses this exhaustive computation. Lean verifies the reduction
and the positive witness.

## Reproduce

```sh
lake build Rule30.BobbinLogicReturnSubstBalanceTerminal Rule30.BobbinLogicReturnSubstBalanceCut
python -m research.bobbin.logic_return.bobbin_logic_return_subst_balance 0110100
python -m unittest tests.python.bobbin.test_bobbin_logic_return_subst_balance
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/subst_balance_search.cpp -o /tmp/subst-balance
/tmp/subst-balance
```
