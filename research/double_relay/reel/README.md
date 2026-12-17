# Two adjacent Rule 110 outputs feed back on every visit

A 16-cell western command moves the register six sites west in ten
Rule 30 ticks. The two adjacent outputs are the next two operands.
Reversing either internal contact, or both together, selects four
different pairs. All four remain distinct on **every** future visit
under one common program.

The strip is exactly two Rule 110 cells wide. Its right exterior is 0.
Its left exterior can be either bit for the first update and is 1
thereafter. Consequently the right value stays constant and the left
value either stays constant or alternates. This is a finite-state
feedback test. We do not have a strip of arbitrary width or a cyclic
tag simulation from this construction.

## The two-cell orbit

Use low site first on each interval. Let R be elementary Rule 110.
Write A,B at offsets 6,3 and zero at the other five sites 0 through 6.
The command at −16 through −1 is 49117. Each entry below is on the same
uninterrupted orbit. The origin J moves to J−6 after ten ticks.

| Tick within a visit | Site | Value |
| --- | --- | --- |
| 0 | J+6, J+3 | A, B |
| 5 | J+3 | complement of X = R(1,A,B) |
| 9 | J−4 | complement of Y = R(A,B,0) |
| 10 | J, J−3 | X, Y |

At tick 10 all five spacers are restored and the command repeats at
the shifted origin. X is A XOR B and Y is B. The first and second
contacts are independently causal. In a comparison orbit, toggle the
tick 5 cell by f and the tick 9 cell by g. The resulting pair is
(X XOR f, Y XOR g), with all spacers intact. Every site west of the
new register agrees with the original orbit. This leaves the future
commands unchanged.

For an independent first left operand L, first put B,A,L at 0,3,6
respectively, use a 24-bit store 8124574 at −24 through −1, and take
the regenerated register at tick 15, origin −9. Its new pair is
R(L,A,B), R(A,B,0). The recurrent strip reads both of these physical
outputs, including their joint effect on the next X. All seven-cell
inputs allow arbitrary eastern continuations.

[The local certificate](../../../Rule30/DoubleRelayReelSweep.lean) checks the
16 possible extra eastern words in the full ten-tick cone of the
seven output sites, for every input and both edits.
[The loop](../../../Rule30/DoubleRelayReelSweepLoop.lean) proves arbitrary
iteration, the two-input intervention and the full three-input start.
The main statements in `Rule30.DoubleRelay.Reel.Sweep` are
`feedback`, `Live.report`, `Live.independent` and `sweep`.
[Stock](../../../Rule30/DoubleRelayReelStock.lean) constructs the common west
by finite prefixes. The exact Python periods below come from a
separate finite context check.

## The ninth scan cell and the speed obstruction

For a conventional seven-cell register A,B,C at offsets 6,3,0 and
the 24-bit scan 7234849 XOR S, the tick 11 cell at −1 is H = R(A,B,C).
At tick 15, sites −9 through −3 store B,C,S in the same register
format and site −2 is zero. Site −1 gives an extra cell D equal to

    (NOT C) OR (B AND NOT A)

provided that input site 7 is high in the single case A=0,B=C=1.
In that case, a low site 7 permits both values of D in different
eastern contexts. No extra assumption is required for the other
seven triples. If C=0, H=B. If C=1, H=(NOT B) OR D.

The store 8124574 XOR S instead gives H,C,S and an eighth cell NOT H
at tick 15. This automatically supplies the guard for a following scan.
[The base proof](../../../Rule30/DoubleRelayReel.lean) includes `ninth`,
`recovered` and `ready`.

[The merge proof](../../../Rule30/DoubleRelayReelMerge.lean) establishes a
limitation on the original scan speed. Start with B=C=1, opposite A
and the same western half-line. The emissions at tick 11 are opposite.
At tick 19 both rows have 13 XOR S on −5 through −1 and agree everywhere
to the west. In particular the ordinary next high slot, tick 30 at
site −12, must agree for **any** common western controls.
`noNextHigh` concerns this slot and this family of starts only.

## A retimed return of the emitted bit

Keep B=C=1 and the guard above. Use five additional western sites so
that a 29-bit command ends with the same 24-bit scan. The tick 11 and
tick 15 cells at −1 both equal H = NOT A. In a separate test, reverse
site −1 only at tick 11. Write v for its resulting value, so v=H in
the ordinary run. Site −1 at tick 15 also becomes v.

| 29-bit command | S | Return tick | New origin | High slot | Eighth cell |
| --- | --- | --- | --- | --- | --- |
| 231515177 | 0 | 22 | −7 | v | v |
| 231515166 | 1 | 21 | −8 | NOT v | 1 |

Both returns restore B=C=1. The 21-tick version always restores the
guard too. It repeats autonomously, and a single tick 11 intervention
inverts every later high slot and report. The 22-tick version gives v
in the high slot directly but does not always restore the guard.
[Catch](../../../Rule30/DoubleRelayReelCatch.lean) proves `exposed`, `caught`
and `protectedSide` for both. [Run](../../../Rule30/DoubleRelayReelRun.lean)
proves `send`, `Live.report`, `Live.edit` and eventual periodicity.
The 21-tick branch carries one bit.

## Replay

The replay constructs each western profile once. With width w and
duration t, the next cell at j must give the target at j+w after
evolving to site j+t. The 2t known cells immediately east of j
determine that bit by left permutivity. Repeating a whole 2t-bit
context at the same target phase closes the profile. The store target
is the two-cell strip. The two recurrent targets are their own
translated copies. The run length and the inputs do not enter the
western compilation.

| Mode | Finite west patch | Outward period |
| --- | ---: | ---: |
| Two-cell strip | 18 | 627 |
| Initial store and strip | 113 | 627 |
| 21-tick return | 3436 | 99492 |

The examples use an initial triple LAB, a direct pair AB and a single
high slot A respectively. The edit index starts at zero and counts
ten-tick visits after any initial store, or 21-tick visits in catch mode.

```sh
python3 -m research double_relay_reel 001 -n 6
python3 -m research double_relay_reel 01 --edit 2 --mask 11
python3 -m research double_relay_reel 1 --edit 1
python3 -m unittest discover -s tests -p test_double_relay_reel.py
lake build Rule30.DoubleRelayReelRun Rule30.DoubleRelayReelSweepLoop
```
