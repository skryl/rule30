# A nonregular marked tag language with a fixed Rule 30 alarm

**One table, every finite binary input, including the empty input.**
Initialize the finite patch once and check `0010101101010` at sites
−12 through 0 on every tick. The pattern appears exactly on inputs
whose cyclic tag program eventually reads a one at phase 3.
[Lean proves the equivalence and exact first report time](Rule30/SparseTagAlarm.lean).
There is no moving observer or external schedule in this detector.

This is a decidable tag system. The installer processes the literal
input into lists of signs and writes pairwise XOR packets. Rule 30
performs the final population test. The proof concerns recognition
of the marked event. It does not recover successive tag configurations
from these rows, support arbitrary programs or prove universality.

## Run the table

Read one bit at a time starting at phase 0. Consume the bit, append
the indicated word if it was one and advance modulo 14. On an empty
tape no further action occurs. Only a one **read at phase 3** marks.

| Phase | Appendant on one |
| --- | --- |
| 1, 8 | D = 0100000 |
| 7 | U = 1000000 |
| 10 | E = 0001000 |
| All others, including 3 | Empty |

An initial tape `00000000001000` writes E. Phase 3 of the next pass
marks at command 17. The first Rule 30 report is at tick 102,000.
Changing bit 1 to make `01000000001000` writes D then E. The tag
queue now repeats and the same detector stays silent forever.


~~~sh
lake build Rule30.SparseTagLanguage
make orbit_fast hidden_tile_pin
python3 sparse_tag.py 01 --orbit
python3 sparse_tag.py 00000000001000 --orbit
python3 sparse_tag.py 01000000001000 --orbit
python3 sparse_tag.py DUUEU --letters
python3 -m unittest discover -s tests -p test_sparse_tag.py
~~~

Without `--orbit` the [replay](sparse_tag.py) runs the raw tag
interpreter and computes the timing prediction separately. With
`--orbit` it also scans the actual Rule 30 cone. A short tape can
require hundreds of thousands of ticks. Use the compiled runners.
The proof of infinite silence comes from Lean.

## Why the table is nonregular

A 14-bit frame with a single one at 7, 1 or 10 writes U, D or E
respectively. Write m copies of U, then D, n copies of U and E.
The next pass starts at phase 0. It marks eventually exactly when
m differs from n. A finite automaton reading the original tape would
need to distinguish arbitrarily many possible m values before seeing
the second field. [The proof](Rule30/SparseTagLanguage.lean) applies
to both the source predicate and the alarm as a function of the
literal input.

## Why every alignment works

The [first sweep](Rule30/SparseTagScan.lean) extracts each possible
phase-3 input bit as a separate literal and collects the tokens
written by the other phases. Its ending phase is the input length
modulo 14.

* **Off the seven-bit grid.** The positions 0, 1 and 3 have six
  distinct nonzero ordered differences modulo seven. At any nonzero
  shift only one kind of token can act on an active slot. What
  survives must be a different kind, so the same shift cannot act
  on it again. It suffices to include the phase-3 literals of this
  [one more pass](Rule30/SparseTagOffset.lean).

* **On the grid.** Tokens start at phase 0 or 7. U is erased at
  phase 0 and copied at 7. D always copies. E marks at 0 and
  copies at 7, returning to phase 0. Without an E the queue can
  never mark. [These are statements about the literal bit steps](Rule30/SparseTagAligned.lean).

For a complete record X followed by E, begin at −1. Each U
subtracts one and each D maps z to −1−z. Call the final value the
rank of X. An odd rank marks at E. An even rank recirculates at
half the rank. Thus a list of complete records [marks exactly
when at least one rank is nonzero](Rule30/SparseTagRound.lean).
This establishes the comparison on the two runs of U above.

The ends of a general tape can split a record. Let X precede the
first E and Y follow the last. Begin X at z = −1 in phase 0 or
z = 0 in phase 7. Let r be its final value and s be +1 for an
even number of Ds in X, −1 otherwise. Replace the two fragments
by the single test

```
r + 2s (rank(Y) − z) = 0.
```

If r is odd, the first E already marks and this equation fails.
Otherwise the regenerated part of X joins Y across the tape
boundary. The left side is twice that joined rank, as proved in
[Closure](Rule30/SparseTagClosure.lean). The middle records still
use their usual tests. [Split](Rule30/SparseTagSplit.lean) covers
empty records and arbitrary starting and ending fragments.


## What is computed where

The [encoder](Rule30/SparseTagSigns.lean) writes sign lists without
adding them. Each U or D contributes a negative unit. A D reverses
all earlier signs. Scanning right to left therefore takes one parity
bit for the current record. Include a negative initial unit for
each ordinary rank. For the joint test, feed two copies of Y's sign
list and, in phase 0, one extra positive unit into X. For each
direct literal b use the two signs encoded as `1b`. A one denotes
a positive unit.

For each list, put the XOR of every ordered pair of signs on the
[packet line](HIDDEN_TILE_BALANCE.md). Lists do not pair with other
lists. For a list with m plus signs and n minus signs there are
(m+n)² packets, including 2mn high packets. The excess of total
packets over twice the high count is (m−n)². The [sum of these
excesses](Rule30/SparseTagPackets.lean) is positive precisely when
some test fails. This converts the entire table to one strict
minority test. The pair expansion uses at most quadratic space.

Given N packets, the timing stripe depends only on N. Rule 30
propagates a physical pulse through the data. On a positive input
with h high packets, the first alarm is at tick 1,224 + 7,140N +
1,326h. Neither h nor this tick is required for installation. On a
negative input the pulse misses the opening and the detector stays
silent. The [tests](tests/test_sparse_tag.py) include all raw
inputs through length 14 and all sequences of up to five tokens
in each of fourteen starting phases. The standard [cross-check](tests/crosscheck.py)
compares the complete packet order against Lean.
