# A returning Track register with an unbounded input field

A fixed Rule 30 station preserves the **full remaining input** at
every successful return. The current bit and a previously generated
register jointly select a substitution. One choice erases the register
and produces a stationary alarm. For this family a four-cell detector
fires exactly when the corresponding eight-rule cyclic tag run empties.

The [Spark](../spark/README.md) mechanism supplies the physical
contact. The new [spatial invariant](../../../Rule30/MovingReelSandStore.lean)
identifies a common code for all future requests, even requests beyond
a possible alarm. The [Track](../../double_relay_bobbin_track/overview/README.md) source has
an unbounded but shrinking input. Its only writable register is one bit.
General Track programs and autonomous growth of the input field remain
open.

## A contact every 143 ticks

The [initial row](../../../Rule30/MovingReelSandField.lean) is `code u` for a
finite bit string `u`. It is Spark's row after 457 ticks of initialization.
The [exterior proof](../../../Rule30/MovingReelSandReport.lean) bounds all changes
to the same 143-periodic background by a finite interval linear in the
number of bits. Operation starts immediately. At each successful return,
the western half through site 5 equals `code` of the remaining string,
regardless of the preceding history. At that instant site 5 is the
current request and site 9 is the stored marker.

| Site 9 | Site 5 | Site 6 after 11 ticks | Site 9 after 143 ticks |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 1 |
| 1 | 0 | 0 | 1 |
| 1 | 1 | 1 | Alarm already reported |

If the second 1 has index n starting at zero, the first `0011` at
sites −2 through 1 is at tick `143n + 20`. With fewer than two highs
these four cells avoid the pattern forever. This includes every tick
from tick zero. No receiver operation selects dates for testing.

[The one-site diagnostic](../../../Rule30/MovingReelSandContact.lean) reverses
the carry and the presence of an alarm through tick 20 after any
reachable high by changing site 9 once. The autonomous executions
use no edits. In particular, a single earlier pulse produces an armed
row with the *same entire western field* as an unarmed input.

## Where the later bits are

For any prefix w, index i = |w| and j = 5 − 143i, the physical site
j of `code (w ++ b :: v)` equals site j of `code w` XOR b.
Changing b first changes exactly that site. Every site farther east
agrees regardless of the later bits v. The same statement holds
through site 5 at each successful return.

[The address proof](../../../Rule30/MovingReelSandDistance.lean) uses Rule 30's
left permutivity. The rightmost disagreement moves one site east per
tick. Comparing the repaired fields at the end of a contact recovers
the corresponding earlier position. [Normalization](../../../Rule30/MovingReelSandCode.lean)
removes all dependence on the absolute contact time. In particular
every fixed input length has an injective physical encoding. Appending
trailing zeros gives the same row, so the encoding omits that length
information. Only the current bit is needed for a turn.

## A sparse tape in ordinary cyclic tags

Use the fixed Track word `P = 00110100`. A zero marker is `0P` and a
one marker is `P0`. The [Track word](../../../Rule30/MovingReelSand.lean)
consists of A zero bits followed by that nine-bit marker followed by
B zero bits. Initialize A = 1, B = 8 for the empty request list. For
each bit b prepended, update A to 4A − 2b and B to 4B + 2b. The
resulting tape for n requests has exactly three ones in
`9 + 9·4^n` bits. The ordinary tag input uses eight bits per Track
bit and the entire eight-rule table has 120 bits.

One halving and one substitution select old positions 2, 6, 10, …
and replace each selected 1 with P, retaining selected zeros. If a
is the old marker, the part around the marker contributes the following
selected bits **before** substitution.

| Request | Selected bits | Effect |
| --- | --- | --- |
| 0 | a, ¬a | Rebuild the same marker |
| 1 | 0, ¬a, 0 | Set the marker or leave all zeros |

[The two-turn proof](../../../Rule30/MovingReelSandLane.lean) restores precisely
the guards of the unread list on either successful outcome. The report
precedes exhaustion on a carry, when the residual all-zero tape must
drain. Without a carry, the empty request list leads to a two-turn
cycle. [The ordinary command proof](../../../Rule30/MovingReelSandStop.lean)
and `Sand.seen` identify the tag configuration and raw stored bit at
every live boundary. The physical row represents this sparse source
in compressed form.

## Replay

```sh
lake build Rule30.MovingReelSandContact
python3 -m unittest discover -s tests -p test_moving_reel_sand.py
python3 -m research moving_reel_sand 101 --literal
python3 -m research moving_reel_sand 001 --literal
```

The default replay compares every residual field with a fresh encoding.
Use `--pins` for just the contact sites and detector on larger examples.
Use `--literal` only for short inputs since it expands the tag tape.
Both examples use 4,680 initial tag bits. Native replay gives tick 306
for `101` and no report in the sampled interval for `001`. Lean proves
the latter stays quiet indefinitely.
