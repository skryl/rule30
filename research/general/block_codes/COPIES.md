# Disjoint copies with arbitrary blank gaps

From a single high, **only ticks 3 and 7** of Rule 30 can be made of two
or more disjoint copies of one word of length at least two, with zeros
everywhere else. Both exceptions use the word `11`.

```text
tick   occupied interval   copies and gaps       offsets from first high
  3    1101111             11.1111               0, 3, 5
  7    110111100111111     11.1111..111111       0, 3, 5, 9, 11, 13
```

Adjacent copies may touch. Any number of blank sites may intervene.
Offsets are relative to the first high. We may start the word at its
first high because any leading zeros can go at its end. Require the
copies together to cover **every** high in the entire infinite row.
Smaller pieces of a row can contain many repetitions. Width one
would allow a copy of `1` at every occupied cell in every row.

The [grid version](BLANK_WIDTH.md) instead requires distances between
successive starts to be multiples of the width. Neither exceptional
row satisfies this restriction. [Copies.classify](../../../Rule30/BlankCodeExceptions.lean)
proves the complete list of widths m ≥ 2 at every tick t, including
the trivial one-copy case. A representation exists if and only if
m ≥ 2t+1, or m = 2 and t is 3 or 7.

## Other initial rows

* Start with any finite nonempty row of span B cells, counting both
  end cells. If t ≥ 17 and 2t > B+4 then the shortest possible word
  has length B+2t. Every valid representation uses exactly one copy.
  These are sufficient conditions. An individual seed may reach this
  regime sooner.
* For an arbitrary seed with a leftmost high, all bounded widths
  above one disappear permanently, even if the seed extends
  infinitely far to the right. This allows the width, word, number
  of copies and gaps to change at every observation.

There is an [exact cutoff for each starting span](../../../Rule30/BlankCodeExactSpan.lean).
For a given t ≥ 17, **some** seed of span B admits disjoint copies
at tick t if and only if

* 2t ≤ B, or
* B has remainder 2 on division by 3 and 2t ≤ B+4.

If the resulting last age is below 17, no late repetition is
possible at that span. The maximum can decrease when B increases.
A 32-cell seed can reach tick 18, while a 33-cell seed cannot even
reach tick 17. These are maxima over all seeds of that span.

The [sharp upper bound](../../../Rule30/BlankCodeSharp.lean) is
[attained for arbitrarily large seeds](../../../Rule30/BlankCodeAttain.lean).
Take 2n copies of `100` followed by `11`. This seed spans B = 6n+2
sites. At tick two there are two pairs of highs. Their growing copies
meet at t = 3n+3, so 2t = B+4. At n = 5 this gives two copies of
length 34 at tick 18 from a 32-cell seed.

For any B with remainder 2, use (B−2)/3 copies of `100` followed
by `11`. For all other B, a [solid block with a single hole](../../../Rule30/BlankCodeSolid.lean)
works. Write B−2 ones followed by `01`. The first update splits
it into two copies of `11` with their starts B sites apart.

The [schedule theorem](../../../Rule30/BlankCodeSchedule.lean)
predicts every repetition after startup from a single earlier row.
For t ≥ 17 a repetition exists exactly when the row at tick seven
splits into identical copies with at least 2(t−7) blanks between
them. The earlier word may even be a single cell. For any given
finite seed, those late ticks form a single interval, possibly empty.

See also [Copies.exact, single and disappear](../../../Rule30/BlankCodeIrregular.lean).
Neither statement imposes a repeating clock or requires the encoding
to work on other rows. These results leave open overlapping copies,
additional words, a nonblank western background and other ways of
representing data. They place no general limit on universality.

## Why the gaps do not help

1. [Cuts](../../../Rule30/BlankCodeCopies.lean) are positions outside
   the strict interior of any copy. At tick eight or later, the
   leading eight sites are either `11001000` or `11011110`. For
   widths at least eight, every copy starts with that same marker.
   Each marker forces the two previous-row sites just before and
   at its start to be zero. Integrating blank gaps from right to
   left carries those two zeros to every cut. To start from an
   infinite tail, use the next occurrence. In a finite tail use
   the known zeros beyond the last occupied site.
2. [Reverse a tick](../../../Rule30/BlankCodeUneven.lean). The two
   zeros determine the previous word from right to left. The copy
   offsets remain the same relative to the moving edge, and all
   gaps stay blank. The previous word ends with two zeros. In
   forward time the last high inside each copy advances exactly
   two places relative to its first high.
3. Pull a representation back to tick seven. The span of highs
   within a copy at tick t is therefore at least 2t−13. Two copies
   would require a total span of at least 4t−26. The whole row
   has just B+2t cells from its first through its last high.
   For an unbounded eastern tail the same argument applies once
   finiteness of the support stops changing. This can change at
   most once.
4. [Small widths](../../../Rule30/BlankCodeShort.lean) are handled
   separately. At tick fourteen or later the first thirteen bits
   have only four possibilities. Add any three bits, advance
   three ticks and [read greedily](../../../Rule30/BlankCodeGreedy.lean)
   from the first high. From tick seventeen on, all widths from
   two through seven fail within the first sixteen sites.
5. The [startup check](../../../Rule30/BlankCodeExceptions.lean)
   for the single high examines every shorter word at ticks
   zero through sixteen. [Two explicit placements](../../../Rule30/BlankCodeDouble.lean)
   prove sufficiency at the exceptional ticks. Lean checks all
   finite tests in the kernel.

## Closing the 22-cell gap in the bound

The direct span argument above already excludes repetitions when
2t > B+26. To tighten the cutoff to B+4, suppose 2t > B+4 at age
t ≥ 17 and use the schedule theorem. At tick seven, a second copy
can fit only if the first copy spans at most eleven cells. A third
copy cannot fit at all. So pad both words to eleven sites.

An [inverse scan](../../../Rule30/BlankCodeStack.lean) works through
seven rows at a time. It carries two bits from each previous row,
starts at zero beyond the eastern edge and must return to zero
before the western edge. The first eight bits of the tick-seven row
have only three possible values. Thus there are 24 possible words
of length eleven. For each one, after scanning the eastern word
the carry on blank sites [repeats every six sites after at most
fourteen steps](../../../Rule30/BlankCodeTest.lean). That reduces
all gaps to lengths zero through nineteen. Passing the western word
never leaves zero. [This rules out the last remaining cases.](../../../Rule30/BlankCodeRead.lean)

## Why the remainder matters

Suppose only that 2t > B, with t ≥ 17. [Two clusters](../../../Rule30/BlankCodeTwins.lean)
still have to fit at tick seven, each spanning at most thirteen
cells. Pad both to thirteen and call the intervening blank gap g.
There are three possibilities for the first eight sites and five
remaining bits to choose, giving 96 candidates. The inverse carry
after 29 blanks equals the carry after 23 for every candidate. A
[kernel check](../../../Rule30/BlankCodeCeiling.lean) and [induction](../../../Rule30/BlankCodeResidue.lean)
leave just these possibilities.

| Tick-seven word, west to east | Last high offset | Gap constraint | Initial span |
|---|---|---|---|
| `1101111011010` | 11 | g divisible by 3 | g+11 |
| `1101111000111` | 12 | g ≡ 5 mod 6 | g+12 |

The initial span is the span of the tick-seven row less fourteen.
In both cases it has remainder two modulo three.

## Which seeds beat the baseline?

[Lean classifies the seeds themselves](../../../Rule30/BlankCodeTerminal.lean).
For t ≥ 17 and 2t > B, up to translation these are **all** the
possibilities. In each row of the table n is any nonnegative integer
satisfying the span and time constraints.

| Initial seed | B | Requirement |
|---|---|---|
| `(100)ⁿ11` | 3n + 2 | 2t ≤ B + 4 |
| `(101110)ⁿ11000001110011001` | 6n + 17 | 2t ≤ B + 2 |

At the last attainable tick in this range only the first family
survives. For example, at B = 35, both work at tick 18 and only
`(100)¹¹11` works at tick 19. By tick 20 neither can work.

The [finite base cases](../../../Rule30/BlankCodeForms.lean) give
exactly the two clusters in the previous table. Prepending one
period shifts only the right cluster at age seven. The left part
agrees with the old seed and farther right the entire past light
cone is translated by one period. [This proves the two formulas
by induction.](../../../Rule30/BlankCodeExtend.lean) The rows are
finite. Two different finite seeds have a rightmost difference,
and it persists at speed one forever. Each of the two possible
rows at tick seven thus has a [unique finite past](../../../Rule30/BlankCodeUnique.lean).
Growing the disjoint clusters forward until they touch proves
sufficiency.

## Replay

```sh
make orbit_fast
python3 -m research.general.block_codes.copies 1 --ticks 1 3 7 8 16 17 64
python3 -m research.general.block_codes.copies --span 32
python3 -m research.general.block_codes.copies --span 35 --at 18
python3 -m unittest tests.python.general.test_block_copies
```

The simulation uses the native runner when available. The `--span`
option constructs an optimal seed. The `schedule` function uses
only tick seven to predict all repetitions starting at tick 17. The tests also
generate all disjoint placements on rows up to nine sites wide to check
the greedy recognizer independently. The replay illustrates the result.
The Lean argument covers arbitrarily late ticks.
