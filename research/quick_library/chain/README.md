# A written bit selects the next gate on an unbounded scan

One finite patch gives a sequence of conditional writes on successively
deeper rays. **Each answer is the very next source bit, at the tick of
the write.** The previous bit selects which of two clocks to follow.
The clocks describe events that already take place. They supply no
instructions to Rule 30.

A concrete example has two distinct timings and two different update
rules. Every combination of the selector and the next two operands occurs
repeatedly. An arbitrary finite list of operands can also be prepared,
including any finite tail of the register left after reading the list.

[Switch](../../../Rule30/QuickLibraryChainSelect.lean) ·
[Gate](../../../Rule30/QuickLibraryChainGate.lean) ·
[Whole register](../../../Rule30/QuickLibraryChainWord.lean) ·
[Observer](../../../Rule30/QuickLibraryChainCursor.lean) ·
[Replay](quick_library_chain.py)

## A switch at three consecutive levels

Ray j means physical site j + t at tick t. Use the continuing
[274-site pair reader](../braid/README.md) with initial address
zero and no explicit records. The left exterior repeats the pair 10.
The right exterior is blank.

For every m ≥ 0, put T = 192 + 384m. Read Q and R from rays 16 and
14 at ticks T + 1 and T + 2. Put X equal to ray 14 at T + 1.

* The first write gives Q equal to the complement of the bit on
  ray 16 at T.
* At T + 1 ray 15 is zero, so the next tick writes R = X XOR Q
  on ray 14.
* Use the following table to locate the next instruction. B and C
  denote rays 10 and 9 at its listed tick. The primed values are on
  the same rays one tick later.

| Q | Tick | B′ | C′ |
| --- | --- | --- | --- |
| 0 | T + 4 | B XOR NOT R | C XOR B |
| 1 | T + 3 | B XOR NOT R | C XOR (B OR NOT R) |

Q selects a one- or two-tick delay from the writing of R. It also
selects whether R participates in the write to C. All eight triples
Q, R, B occur in each aligned group of eight visits.
[Switch.forward](../../../Rule30/QuickLibraryChainCarry.lean) identifies B′
as the next input of the unbounded scan.

The two clocks tell an observer which interactions to compare. A
single-site edit of Q need not reproduce all the surrounding cells of
the other clock.

## A four-way time code

Let Z be ray 10 at T + 2. In the next table each entry is the XOR
of ray 10 with Z. **Exactly one** of these four consecutive ticks
differs from Z.

| Tick | T + 4 | T + 5 | T + 6 | T + 7 |
| --- | --- | --- | --- | --- |
| Difference | Q AND R | NOT Q AND NOT R | NOT Q AND R | Q AND NOT R |

For Q = 1 the scan takes the first result, for Q = 0 the second.
The chosen B′ therefore simplifies to Z XOR NOT X. The two timings
and the effect on C remain different.

More generally, write f as a four-bit truth table with address
Q + 2R. At the following delays **from T + 2**, ray 10 equals
Z XOR f(Q,R). At delay 36 it is back to Z for all inputs.

| f in hexadecimal | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Delay | 36 | 3 | 5 | 17 | 4 | 28 | 9 | 7 |
| f in hexadecimal | 8 | 9 | A | B | C | D | E | F |
| Delay | 2 | 8 | 22 | 46 | 16 | 6 | 32 | 1 |

[Switch.function](../../../Rule30/QuickLibraryChainTable.lean) proves the
whole table. The four phases repeat, with Z inverted on the next
four visits. [Switch.program](../../../Rule30/QuickLibraryChainCarry.lean)
lets any one of these raw results serve as the address of a further
scan. The table number selects an observation time. For every choice
of Q, R, Z, subsequent finite operand sequence and remaining finite
register contents, such visits occur arbitrarily late on this orbit.

## Why the writes continue

At level e let P = 192 × 2^e. Compare the initial row to the moving
row after P ticks and take the rightmost difference r. Every ray above
r repeats after P, and r inverts, at **every** tick. The first change
s for 2P lies strictly below r. The first eight positions in the example
are 17, 16, 14, 10, 3, −2, −7, −9. The
[bounded search](../../../Rule30/QuickLibraryChainLocate.lean) works for every
continuing pair-reader input. The launch at the end of a finite
program of pairs is never required to move or reset externally.

Begin at any tick b, with visits separated by P. Compare the OR of
rays s + 1 and s + 2 at corresponding ticks of the first two visit
intervals. There must be a difference. Otherwise s would return after
2P, contradicting its inversion. Let d be the first difference,
0 ≤ d < P. The OR at this delay alternates with the visit number, so
it equals the launch value A at r, up to a fixed sign. Call this OR H.
Ray s + 1 at the same moment equals H AND K for a fixed bit K.

With B, C and D on rays s, s − 1 and s − 2 at the interaction,
the first two writes take one tick and the third takes two.

    B′  = B XOR H
    C′  = C XOR (B OR (H AND K))
    D″  = D XOR (H AND (B = C))

The last identity follows directly by expanding two ticks of
Rule 30. Every four consecutive visits have all four A,B assignments.
The [comparison proof](../../../Rule30/QuickLibraryChainInput.lean) changes
the phase on the band from s + 1 through r. It preserves B until the
two answers differ. This can require multiple sites. Separately the
initial cells on s − 1 and s − 2 can be set to realize arbitrary C,D
while retaining the same A,B choices and clocks.

Every visit belongs to one of two classes, identified by A. Their
first writes occur at b + d + 1 and b + d + 1 + P. Each class now
has period 2P, with its own next delay. The
[child clock](../../../Rule30/QuickLibraryChainRoute.lean) starts at exactly
the writing of B′ on s. Iteration gives strictly later times and
unboundedly decreasing ray indices. This also applies to the
[generated writes after repeated tape sweeps](../../../Rule30/QuickLibraryChainBridge.lean).
The first bit of such a chain is exactly the one the pair reader
reloads on its next visit.

## What happens to the remaining memory

Read the rays of the present and all higher levels at launch. These
form the current register. Its first n bits distinguish the visit
number modulo 2^n and realize every n-bit word. The proof of
[Stage.consume](../../../Rule30/QuickLibraryChainMemory.lean) shows that two
registers agree through n + 1 bits exactly when their first bits agree
and their respective child registers agree through n bits.

Because d is the first different mask, the movement of the second
digit before the write has the same XOR correction on both branches.
The new first digit is a signed XOR of the old first two. The
[forward and inverse formulas](../../../Rule30/QuickLibraryChainWord.lean)
compute each later digit from a finite prefix. Given the consumed
address the remaining logical data are recoverable, even though their
physical representation changes.

The [compiler](../../../Rule30/QuickLibraryChainProgram.lean) chooses a visit
backwards from the required data. It can start a fresh row at that
phase with a [finite patch and the same two exteriors](../../../Rule30/QuickLibraryChainEncoding.lean).
The observer begins at tick zero and needs neither the chosen visit
number nor the desired data. At every step it reads the address,
looks up the fixed delay and follows the child for that address.

## Checks and limits

```sh
lake build Rule30.QuickLibraryChainCursor
make orbit_fast
python3 -m research quick_library_chain 10110 --address 1 --tail 0 --switch
python3 -m unittest discover -s tests -p test_quick_library_chain.py
```

The example chooses root visit 89. Starting on the compiled patch,
writes occur at ticks 1, 2, 5, 8 and 9 on rays 16, 14, 10, 3 and −2.
The independent runner checks physical windows, including the two
branches and all sixteen Boolean tables. A second observer follows the
compiled row without a visit number. The compiler and clock searches
can be exponentially expensive.

**Remaining gap.** This is a consuming scan with an observation rule.
The child visit number is the parent number divided by two, rounded
down. It eventually reaches zero, although the later raw bits need
not be zero. The contacts run on forced periods. The proof supplies
neither general access to consumed records nor a stationary detector
for an unrestricted computation.
