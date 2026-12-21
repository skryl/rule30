# A moving oscillator reports its first failed beat

A fixed 193-site detector sees the result of scanning an arbitrarily
long operand. The first failed transition can occur at the computed
launch or anywhere in the following digit sequence. Lean characterizes
the detector at **every ordinary tick**. The computation uses one row
between an alternating western background and a blank eastern background.
A second run with a single-cell change tests the causal role of a selected
digit.

The [protected-register variant](MAJORITY_STORE.md) routes the same
live computation into two persistent cells. Both bits pass a fixed
receiver and control later arithmetic on that orbit. This variant
uses a different western background and scheduled observations.

## One example

The [signed](MAJORITY_SIGNED_ZERO.md) program `AS` with inputs `11`
adds and then subtracts one, giving zero. A seven-digit operand occupies
sites 5680, 5676, 5672, 5668, 5664, 5660 and 5656 at tick zero. The
reference at those sites is `0111111`. With `0111100` instead, the first
mismatch has index 5. At tick 369 the observed pair is at 6055 and 6056.
It moves one site west per tick. The first twelve transitions follow
the ordinary rhythm. From tick 381 to 382, `01` goes to `10`. The
western high bit at site 6042 is the trigger.

| Signed inputs | Raw operand | First broken transition | First stationary report |
|---|---|---|---|
| 11 | 0111111 | None | None |
| 11 | 0111100 | 381 to 382 | 40801 |
| 11 | 0111100 with trigger restored to zero at tick 382 | 381 to 382 | None |
| 10 | 0111111 | 369 to 370 | 40801 |

The same detector starts at site −194 for every example. Restoring
the trigger is a diagnostic intervention made after the broken
transition. The ordinary run needs no intervention.

## What the detector receives

Use the first contact of a [weighted](MAJORITY_SHIFT.md) or legal
signed launch. Write `T` for its date, `P` for the western cell of
the observed pair, `N` for the computed count and `r ≥ 0` for padding.
The pair at elapsed time `s` occupies `P−s,P−s+1`. Its ordinary next
value is `01` after `00` and `00` after any other pair.

* Transition 0 fails exactly when `N > 0`. The two launchers have
  different pairs on this transition but carry the same flag.
* Transition `2+2r+2k` fails exactly when **code digit k** is set.
  A length-n word has slots `0 ≤ k < n`.
* All other transitions before the end at `3+2r+2n` are ordinary.

At the start of each digit the pair is `0,NOT b`, where `b` records
whether any earlier transition failed. A digit `a` supplies western
input pairs `(NOT a,1)` and `11` in [diagonal order](../lamp_stop/BORROW.md).
Ordinary Rule 30 gives

```text
(0, NOT b) → (a,b) → (0, NOT (a OR b)).
```

One final normal beat hands the flag to any finite sequence of
Boolean instructions and serial subtractions. On an empty sequence
the detector fires exactly if at least one actual transition failed,
and then only at a fixed date depending on the geometry. Changing
the generated western cell in `(a,b)` to `c` gives exactly the outcome
for `c OR b` followed by the same remaining digits and instructions.

For a zero weighted launch with first set digit k, the first high
memory cell at contact has index `4r+4k+3`, counting west from `P−3`.
This also triggers the [local arithmetic](MAJORITY_TRIPLE.md). Restoring
the failed bit reverses the next eastern selector and the arithmetic
output two ticks later.

## Raw addresses and encoding

The first differing code digit of two equal-length words fixes their
rightmost differing **tick-zero** cell, even if all later digits differ.
For digit k this site is

```text
A(k) = P−3−T−(4r+4k+3).
```

A rightmost difference propagates east by one cell each tick. The two
incoming cells per tick of the westbound scan encounter that difference
without skipping a ray. This determines its original position.

Every vector of n desired bits can be placed at these n sites. The
loader starts with zero code digits and both the input pins and the
unselected suffix low. At each k it compares the current initial cell
at `A(k)` with the desired bit, selects the unique matching code digit,
and continues. Later choices leave all earlier sites fixed. It never
runs the signed or weighted calculation to choose the operand.
Loading the actual processor pins afterward alters only those pins.

With an empty instruction sequence the stationary report condition
is `N > 0` or any difference between these n initial sites and the
zero-code reference. When `N = 0` the **first** mismatching site gives
the slot of the **first** failure. Later failures depend on the code.
The cells between operand sites can depend on earlier operand choices.
This is a triangular encoding. A projection reduction would require
stronger independence of the remaining cells.

The weighted orbit retains its later dyadic readouts up to the
chosen padding. The signed orbit retains its terminal three-bit
arithmetic for `r ≥ 1`. The detector here receives a separate operand
on the **first** track. Routing the later unencoded valuation-dependent
break to this all-time detector remains open. This is a finite scan
with an externally selected width and program.

## Replay and proofs

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_word 11 0111100 --program AS --raw --scan
python -m research.general.grid_revisit.grid_revisit_majority_word 11 0111100 --program AS --raw --scan --flip 5
python -m research.general.grid_revisit.grid_revisit_majority_word 0 00101 6:1 000 --r 1
RULE30_SHIFT_DOCK=1 python -m unittest discover -s tests/python/general -p test_grid_revisit_majority_word.py
```

The native scan checks through the expected report date plus one.
All-time silence and uniqueness come from the Lean proofs.

* [Beat transfer](../../../Rule30/GridRevisitMajorityHigherShiftWord.lean),
  [events](../../../Rule30/GridRevisitMajorityHigherShiftWordRoute.lean)
  and [first physical high](../../../Rule30/GridRevisitMajorityHigherShiftWordRaw.lean)
* [All-time detector and repair](../../../Rule30/GridRevisitMajorityHigherShiftWordDock.lean),
  [weighted launch](../../../Rule30/GridRevisitMajorityHigherShiftWordWeighted.lean)
  and [signed launch](../../../Rule30/GridRevisitMajoritySignedZeroWord.lean)
* [Initial differences](../../../Rule30/GridRevisitMajorityHigherShiftWordFront.lean),
  [loader](../../../Rule30/GridRevisitMajorityHigherShiftWordPins.lean),
  [first mismatch](../../../Rule30/GridRevisitMajorityHigherShiftWordCheck.lean)
  and [both complete boards](../../../Rule30/GridRevisitMajorityHigherShiftWordDirect.lean)
