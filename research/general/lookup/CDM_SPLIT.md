# Two separations for Boolean completeness

Castronuovo, Dennunzio and Margara ask in [arXiv:2610.34096v1](https://arxiv.org/abs/2610.34096v1), Questions 5.6 and 5.9, whether allowing repeated variables or replacing the line by a ring can make a seed complete. Both answers are **yes** already for two variables. Both witnesses go to the all-zero row in two ticks.

| Question | Local rule | What works | What fails |
|---|---|---|---|
| 5.6 | Width five, rule 563208 | Repeated variables on the line or ring | One occurrence per variable on either geometry |
| 5.9 | Width twelve, specified below | One occurrence per variable on a 12-site ring | One occurrence per variable on the line |

These examples use the general Boolean local rules allowed in the questions. Neither is elementary. The [Rule 30 lookup](SELECTOR.md) gives unrestricted completeness for every arity. Whether Rule 30 achieves strong completeness for every arity remains open here. These results concern the functions seen in a space-time diagram. They imply no Turing universality result.

## Conventions

Following §§2.2 and 2.5, a width-n window starts at j and writes to j + floor((n−1)/2). Ring size is at least n. A line seed has constant background outside a finite interval. Each initial cell is 0, 1, x or y. A simple seed uses x and y exactly once each. Completeness means that all sixteen Boolean functions occur, each at a space-time coordinate fixed across the four input valuations. Strong completeness requires a simple seed. Time zero counts.

Number a function by its outputs on 00, 01, 10, 11 with respective weights 1, 2, 4, 8. The constants and projections have numbers 0, 15, 12, 10. Exactly ten functions depend essentially on both inputs, since these four and the two negated projections exhaust the other possibilities. For either witness, all ten must occur at tick one. Every window realizing one of them must include both x and y.

[CompletenessSplitCore.lean](../../../Rule30/CompletenessSplitCore.lean) encodes the ring by its periodic lift to the integers. The theorem `periodic_see` verifies that the observed function depends only on the residue. Modulus zero denotes the line. The theorem `width` proves that any rule dying in two ticks needs width at least ten for strong two-variable completeness.

## Question 5.6

Accept exactly these windows, meaning output 1 there and 0 elsewhere.

```text
00011  01011  01100  01111  10011
```

Reading the leftmost input as the high bit gives rule number 2³ + 2¹¹ + 2¹² + 2¹⁵ + 2¹⁹ = 563208. No four-bit suffix of an accepted word is a four-bit prefix of any accepted word. Thus adjacent ones cannot occur after one tick. Every accepted word contains 11, so the second row is zero for every input.

Concatenate these blocks in order, starting at site zero on a zero background or on a ring of circumference 80.

```text
yyyyy  yyx11  yxxy1  y0x11  yyyxx  yyy11  yxxyy  yxx11
y00yx  011yx  y00yy  0yx11  y00xx  0xy11  0yyxx  y0011
```

At tick one, site 5j+2 realizes function j for 0 ≤ j < 16. For instance, block 011yx is accepted exactly for x=y, giving number 9. A simple seed allows only five windows containing x, insufficient for ten essential functions. [Five.split](../../../Rule30/CompletenessSplitFive.lean) proves both geometries.

## Question 5.9

Use the following 24 accepted windows.

```text
000001011111 000001111111 000011111110 000101111100
000101111110 000111111110 001011111000 001111111000
001111111100 010111111000 011111000001 011111100001
011111110000 100000101111 110000011111 110000111111
111000001011 111000001111 111000010111 111000011111
111100000101 111100001011 111111000010 111111110000
```

Every accepted word contains 111. Every accepted word either lacks an accepted predecessor or lacks an accepted successor under eleven-bit overlap. Hence the first row cannot contain 111, and the second row is zero.

Start the ring at `x00001y11111`. Every window sees both variables. The four valuations of the twelve rotations determine 48 distinct binary windows. To reproduce the rule, assign the following target functions by window start and let all remaining windows output zero.

| Start j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Site (j+5) mod 12 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 0 | 1 | 2 | 3 | 4 |
| Function at tick one | 3 | 2 | 13 | 11 | 6 | 8 | 5 | 4 | 1 | 7 | 14 | 9 |

With time zero this covers all sixteen functions.

On the line, a complete simple seed must produce NAND at tick one. In its window, setting x=y=0 gives an accepted word. Changing either variable separately must still give an accepted word. Only two accepted words admit two distinct such edits. Positions are zero-based from the left.

| Word at 00 | Positions of possible 0 to 1 edits | Distance |
|---|---|---|
| 110000011111 | 2, 6 | 4 |
| 111000001011 | 3, 9 | 6 |

Thus the two variables are at least four sites apart. On a line at most 12−4 = 8 windows can contain both. This falls short of ten. [Twelve.split](../../../Rule30/CompletenessSplitTwelve.lean) proves the separation. The proof on the line even allows arbitrary arrangements of the other constant cells.

## Reproduction

[Lean endpoints](../../../Rule30/CompletenessSplit.lean) are `Rule30.CompletenessSplit.question_5_6` and `Rule30.CompletenessSplit.question_5_9`. Finite checks use kernel reduction. [The Python verifier](cdm_split.py) separately reconstructs the width-twelve rule, enumerates the edits and checks all truth tables and the overlap certificates.

```sh
lake build Rule30.CompletenessSplit
python3 -m research.general.lookup.cdm_split
python3 -m unittest tests.python.general.test_cdm_split
```
