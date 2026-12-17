# A nonregular marked tag language with a fixed Rule 30 alarm

**One table, every finite binary input, including the empty input.**
Initialize the finite patch once and check `0010101101010` at sites
−12 through 0 on every tick. The pattern appears exactly on inputs
whose cyclic tag program eventually reads a one at phase 3.
[Lean proves the equivalence and exact first report time](../../../Rule30/SparseTagAlarm.lean).
There is no moving observer or external schedule in this detector.

This is a decidable tag system. The installer processes the literal
input into lists of signs and writes pairwise XOR packets. Rule 30
performs the final population test. The proof concerns recognition
of the marked event. It does not recover successive tag configurations
from these rows, support arbitrary programs or prove universality.

[A second installation](../sparse_tag_frames/README.md) retains the input
at the moving right edge. Its passive reader recovers every live
source frame by computing the passes externally. The physical
detector is still independent of all reader calculations.

A [linear-space installation](../../../Rule30/SparseTagLinear.lean) sends
each sign field and its complement through a [chain of physical
comparisons](../../hidden_tile/curtain/README.md). A fixed 171-cell detector
reports exactly the same language on every tape. The finite patch
has length at most 220519 + 880000n. The installer never counts
the signs or expands ordered pairs. It prepares later fields by
inverting through the earlier stages. The stages load themselves
on one orbit.

## How long can the source take to report?

For a nonempty input of length n, a first mark must occur in the
first **⌊log₂ n⌋ + 3 complete passes** if it occurs at all.
A pass consumes the whole current tape once. The initial scan and
the prefix up to the first record boundary cost at most two passes
together. Each further silent round halves every signed rank. A
nonzero one has absolute value at most n. The empty input never reports.

The [pass bound](../../../Rule30/SparseTagHorizon.lean) uses a general
[boundary lemma](../../../Rule30/Plan/Horizon.lean). Starting a whole pass
at an earlier command can only move its end earlier, since each
command removes at most one bit. Thus the alignment prefix can be
charged as one full pass even if its end cuts across the natural
generations. Physical ticks have a different timing formula in
each installation.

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
python3 -m research sparse_tag 01 --orbit
python3 -m research sparse_tag 00000000001000 --orbit
python3 -m research sparse_tag 01000000001000 --orbit
python3 -m research sparse_tag DUUEU --letters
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
the second field. [The proof](../../../Rule30/SparseTagLanguage.lean) applies
to both the source predicate and the alarm as a function of the
literal input.

## Why every alignment works

The [first sweep](../../../Rule30/SparseTagScan.lean) extracts each possible
phase-3 input bit as a separate literal and collects the tokens
written by the other phases. Its ending phase is the input length
modulo 14.

* **Off the seven-bit grid.** The positions 0, 1 and 3 have six
  distinct nonzero ordered differences modulo seven. At any nonzero
  shift only one kind of token can act on an active slot. What
  survives must be a different kind, so the same shift cannot act
  on it again. It suffices to include the phase-3 literals of this
  [one more pass](../../../Rule30/SparseTagOffset.lean).

* **On the grid.** Tokens start at phase 0 or 7. U is erased at
  phase 0 and copied at 7. D always copies. E marks at 0 and
  copies at 7, returning to phase 0. Without an E the queue can
  never mark. [These are statements about the literal bit steps](../../../Rule30/SparseTagAligned.lean).

For a complete record X followed by E, begin at −1. Each U
subtracts one and each D maps z to −1−z. Call the final value the
rank of X. An odd rank marks at E. An even rank recirculates at
half the rank. Thus a list of complete records [marks exactly
when at least one rank is nonzero](../../../Rule30/SparseTagRound.lean).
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
[Closure](../../../Rule30/SparseTagClosure.lean). The middle records still
use their usual tests. [Split](../../../Rule30/SparseTagSplit.lean) covers
empty records and arbitrary starting and ending fragments.


## What is computed where

The [encoder](../../../Rule30/SparseTagSigns.lean) writes sign lists without
adding them. Each U or D contributes a negative unit. A D reverses
all earlier signs. Scanning right to left therefore takes one parity
bit for the current record. Include a negative initial unit for
each ordinary rank. For the joint test, feed two copies of Y's sign
list and, in phase 0, one extra positive unit into X. For each
direct literal b use the two signs encoded as `1b`. A one denotes
a positive unit.

For each list, put the XOR of every ordered pair of signs on the
[packet line](../../hidden_tile/balance/README.md). Lists do not pair with other
lists. For a list with m plus signs and n minus signs there are
(m+n)² packets, including 2mn high packets. The excess of total
packets over twice the high count is (m−n)². The [sum of these
excesses](../../../Rule30/SparseTagPackets.lean) is positive precisely when
some test fails. This converts the entire table to one strict
minority test. The pair expansion uses at most quadratic space.

Given N packets, the timing stripe depends only on N. Rule 30
propagates a physical pulse through the data. On a positive input
with h high packets, the first alarm is at tick 1,224 + 7,140N +
1,326h. Neither h nor this tick is required for installation. On a
negative input the pulse misses the opening and the detector stays
silent. The [tests](../../../tests/python/general/test_sparse_tag.py) include all raw
inputs through length 14 and all sequences of up to five tokens
in each of fourteen starting phases. The standard [cross-check](../../../tests/crosscheck.py)
compares the complete packet order against Lean.

## A bound on the first mark

If a tape of length n > 0 ever reaches a mark, its first such
command, numbered from zero, is strictly below

    n + 7n (2 + floor(log₂ n)).

The [deadline proof](../../../Rule30/SparseTagDeadline.lean) charges n
commands for the input scan and 7n for closing a partial record
or checking the misaligned symbols. Each later unmarked pass
[halves all signed ranks](../../../Rule30/SparseTagLimit.lean). Ranks
start with magnitude at most n, and these passes cannot increase
the number of symbols. The empty tape stays silent.

[The total size proof](../../../Rule30/SparseTagSpace.lean) bounds the
number of packets by (4n+1)². The source deadline is independent
of the physical tick count. A [frame schedule](../../../Rule30/SparseTagClock.lean)
for an auxiliary reader uses the width of the padded source
frame. It does not supply a trigger to the detector.

## One packet per free bit

[Direct](../../../Rule30/SparseTagDirect.lean) gives a smaller installation
for a family of tapes from this same program. Write two arbitrary
bit strings x and y as 14-command blocks. Only slot 7 of a block
varies. All other slots are zero. Between the fields put a block
with its one in slot 1, and finish with a block with its one in
slot 10. After one generation the tape reads

    U^a D U^b E

where a and b are the respective numbers of ones. A mark will
occur exactly if a differs from b. The initial pass cannot mark.

Give [the direct comparator](../../hidden_tile/difference/README.md) the bits
of x, then the complements of the bits of y. Set the threshold to
the length of y. That takes one 8,280-cell packet per free bit.
No count or pairwise XOR is prepared. The detector tests
`010101101` at sites −11 through −3 every tick. Let N = |x|+|y|.

| Source | First report |
| --- | --- |
| a < b | 1224 + 7140N + 1326(a + \|y\| − b) |
| a = b | Never |
| a > b | 1274 + 7140N + 1326\|y\| |

For x = 010 and y = 00, the first marked read is command 115,
numbering from zero. The first stationary report is at 39,626.
Change y to 01 and the alarm stays silent forever.

[Lean also proves](../../../Rule30/SparseTagDirectBound.lean) that if
both fields have length n, a one-pass deterministic scanner needs
at least n+1 states, even if it is designed for that n. This holds
both on the literal tape and on the installed finite patch. On
the patch, [cut between the two sets of packets](../../../Rule30/HiddenTileDifferenceSplit.lean).
The west part depends on y and the common length, the east part
on x and that length. Two different counts in y cannot leave the
scanner in the same state. Choosing x to match just one of them
would then give the same answer for different outcomes.

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research sparse_tag_direct 010 00
python3 -m research sparse_tag_direct 010 01
lake build Rule30.SparseTagDirectBound
~~~

On arbitrary closed records `X E`, where X is any string of U and
D, the same nine-cell test works after routing one sign per token
and an extra starting sign. The quadratic installation above still
handles unstructured input with multiple records or incomplete blocks.
