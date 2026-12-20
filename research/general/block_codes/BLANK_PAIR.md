# Two words including a blank cannot emulate an elementary rule

The [exact width theorem](BLANK_WIDTH.md) strengthens the conclusion.
Even at arbitrarily sparse ticks, bounded-width tilings eventually
disappear. The word and alignment may change at each reading.

The [all-clock proof](BLANK_GAPS.md) also rules out bounded gaps
between valid whole rows on any orbit with a first high.

Pick a length m and a nonzero binary word w of that length. Encode a
logical 0 as m zeros and a logical 1 as w. Let any two-sided binary
sequence choose the blocks independently. Run ordinary Rule 30 for m
ticks. Must the result again consist entirely of these two blocks on
the same grid?

**Only at m = 1.** [The Lean theorem](../../../Rule30/BlankCode.lean)
covers every width, including multiples of 32. It assumes no particular
rule for updating the symbols. The input domain here is smaller than in
the [total decoder theorem](SIXTEEN.md). Only two out of the possible
words are legal, but we insist on a legal output.

This is a second proof of a special case of Trevor Cappallo’s
[white-block theorem](https://github.com/WolframInstitute/Rule30PrizeKit/pull/724).
That theorem covers **every** freely concatenable alphabet containing
a blank. If there is one other word, closure at equal time and space
scale forces the alphabet to contain all words. See also the
[four-rule restriction](https://github.com/WolframInstitute/Rule30PrizeKit/pull/663)
for arbitrary binary alphabets.

Hudcová and Mikolov, [*Computational Hierarchy of Elementary Cellular Automata*](https://arxiv.org/abs/2108.00415)
(2021), tested Rule 30 through block size 11. Their Hypothesis 9
has counterexamples. [Cappallo’s Lean construction](https://github.com/WolframInstitute/Rule30PrizeKit/pull/616)
gives a shift on six symbols at width 48 using nonblank words and
two emulations for Rule 45 at width 12.

The [single-orbit theorem](BLANK_WIDTH.md) considers a different
question. Even one particular row can fail to have a tiling, with
no assumption of closure at all. Turing universality remains open.

## Try any word

[Eight tests suffice](../../../Rule30/BlankCodeWitness.lean). The past
light cone of one output block at tick m fits inside three input
blocks. If all triples worked, translating the same test to each site
would give closure. At least one triple must therefore fail.

```sh
python -m research block_codes --ticks 32 --tiles 00000000000000000000000000000000 10000000000000000000000000000001
```

The triple 0, 0, 1 gives the middle output word
`11001000111001111000111101000100`. The command reports the first
block on its moving grid. In m ticks that grid has moved one whole
block east, so this is the middle block on the original grid.

## Why the proof works

### 1. Only four logical rules could survive

Read the **last** high position of w. For the output block at the
origin, the westernmost input of this cell's m-tick cone is exactly
the last high position of the western input block. Flipping the west
symbol changes that bit, and every site farther east in that same
block is already zero. Rule 30 passes this change through m left
inputs by XOR. Under closure the logical update must therefore be

    west XOR g(center, east).

A blank row stays blank, so g(0,0) = 0. A single w grows left by
exactly m sites in m ticks. The new first high must belong to a w in
the western block, so g(0,1) = 1. The two remaining entries leave
rules 30, 90, 150 and 210 in the usual Wolfram numbering.
[Derivation](../../../Rule30/BlankCodeRule.lean)

### 2. Rules 90, 150 and 210 repeat too much near a moving edge

Read site j at position j minus the number of logical steps. Its next
value is the bit two places to its west XOR g applied to its immediate
western neighbor and itself.

For rule 150, begin with a half-line of ones. Each site updates by
XOR with a function of earlier sites. For rules 90 and 210, begin with
the half-line 101010… instead. Odd sites stay low, and each even site
updates by XOR with the site two places earlier. In all three cases,
the first n positions return after 2^n steps. Indeed, when all earlier
positions repeat, the next position either stays fixed or flips, and
two repetitions restore it.

Consequently a sufficiently old physical left edge begins with a
repetition of spatial period 2m as long as we like. This contradicts
[the edge bound](../../../Rule30/CenterEdge.lean). The first high in
any nonempty seed with a blank west has a short marker whose preimages
start with two known lows. Pulling a long repetition of that marker
backward would place a high inside the blank region.
[Prefix return proof](../../../Rule30/BlankCodeRepeat.lean)

### 3. Rule 30 would have to encode itself

Write E for the block encoding and F for one Rule 30 tick. The last
case would give F^m E = E F. Let y be E applied to the all-ones row.
Then y has period m and becomes blank after m ticks. Two facts finish
the argument.

* A periodic row of period coprime to three can become uniform only if
  already uniform. A one-step preimage of a uniform row has period
  three, as a six-bit check shows. Coprimality forces period one.
  Repeat backward.
* Every row becoming blank in t steps has spatial period
  3 × 2^ceil(t/2), by the [period lifting theorem](../../../Rule30/CenterLift.lean).
  A period here need not be the least one.

If 3 does not divide m, the first fact gives uniformity of y directly.
Otherwise apply E **a second time**. The row E(y) becomes blank after
m² ticks. Its period 3 × 2^r therefore also gives the period m × 2^r,
since 3 divides m. Reading the same high position of each successive
word gives y period 2^r. The first fact again forces uniformity.
[Period argument](../../../Rule30/BlankCodePeriods.lean)

Thus w would be all ones. Start with a lone logical one on zeros.
The logical output starts with two consecutive high symbols, hence
at least four consecutive physical ones. But at every physical tick
from the second onward the left edge starts with 110. The third bit
is a contradiction. [Self-encoding proof](../../../Rule30/BlankCodeSelf.lean)
