# What an unbounded blank scanner would need

Take a state which on blank writes blank, moves right and returns
to itself, and on high halts. The first high can be arbitrarily
far away. This is a useful benchmark for the
[live frame criterion](CyclerTwinDuo.md). General universality need
not use this particular state.

For radix five, a passing scanner would force a **five-to-one
divider and an autonomous clock at exactly the same phase history**.
The arbitrary words on the two sides of the register can be
eliminated from the divider equation. The matching clock is still
required. A divider by itself only works on supplied phases.

## An exact equation behind the normalized test

Set the western population to zero. Write F(n) for the high labels
with eastern population n, including the leading 2. Let s be the
history of h entering write phases on the blank branch. It starts
with 4 and the exit history is its one-place rotation. Five-rule
[Duo](CyclerTwinDuo.md) compares outputs after one normalization
sweep. Instead define W(n) to be the **actual** output on F(5n)
after h sweeps. Thus W(n) and F(n) have the same first-sweep
profile.

The common entering and exiting histories imply that each group of
five eastern units leaves the phases at its cut unchanged. Thus
W(n) has the form A U^n C. Also, W(5n) gives W(n) **literally**
after h sweeps, since the positive period absorbs the initial
spelling difference. W(1) must change the outgoing history under
s. Otherwise it would use the blank history, and the common front
would return label 2 where the high branch requires label 1.

## A fixed cut

The same W can admit several factorizations as A U^n C. Call
the length of A an admissible cut. Map this cut to the length of
the descendants of A through s. The new length is also admissible.
Indeed, sending A, each repeated group of five, and C through the
corresponding phases gives another factorization of W(n). The map
is monotone because descendants of a prefix form a prefix of the
descendants. The admissible cuts lie between 0 and the length of
W(0). Iteration from a least admissible cut therefore reaches a
fixed cut.

At equal cut lengths, the factorizations agree word for word.
A and C must reproduce exactly. At the history P between them,

~~~text
U^5 sends P to P and emits U
U   changes P.
~~~

Move A through its first sweep and put the resulting labels after C.
The resulting nonempty word D sends P to its rotation and emits D.
In particular P can actually recur on the ordinary five-rule source.
If one U only affects a later phase of P, move the origin forward
to its first affected phase. Both the divider and the clock survive.
Now the number of threes in U is nonzero modulo five.

[Cut.fixed](../../../Rule30/BobbinLogicReturnCyclerTwinCuts.lean),
[Cut.isolate](../../../Rule30/BobbinLogicReturnCyclerTwinCarrier.lean)
and [Cut.Active.promote](../../../Rule30/BobbinLogicReturnCyclerTwinRotate.lean)
give the construction. [Scanner.charged](../../../Rule30/BobbinLogicReturnCyclerTwinScanner.lean)
proves the conclusion for any passing scanner, with the analogous
equation for other radices too.

## Searching the divider alone

Choose the first output X of one U, of length m, and its nonzero
displacement d. In one sweep the five copies of U emit

~~~text
X  (X+d)  (X+2d)  (X+3d)  (X+4d)
~~~

where additions translate every label modulo five. Each further
sweep must have displacement zero until we recover the final U.
Require this recovered word to have displacement d and to emit X at
the initial phase. [Cut.classify](../../../Rule30/BobbinLogicReturnCyclerTwinProbe.lean)
proves equivalence to the divider equation at that mass. The mass
is [positive and divisible by five](../../../Rule30/BobbinLogicReturnCyclerTwinMass.lean).
[At least three sweeps](../../../Rule30/BobbinLogicReturnCyclerTwinShort.lean)
are necessary regardless of mass.

The [native search](duo_pressure.cpp) tries all X and d and all
eligible phase histories. It places no separate bound on the
literal length of U or the intermediate words. At m=5 through
period 16 it found exactly twenty charged identities, five each
at periods 9, 11, 13 and 15. Every U was `112322` or its rotation
`123221`, always with d=1. Here are the five at period 9.

| History | Unit | First output |
|---|---|---|
| 441100112 | 112322 | 11011 |
| 041100123 | 112322 | 22122 |
| 141220340 | 112322 | 33233 |
| 231230340 | 112322 | 44344 |
| 231330301 | 123221 | 43440 |

These are native enumeration results. The second row is the known
[nine-sweep divider](PressureNine.md). No matching autonomous clock
has been established for these candidates.

## What a matched pair would already do

If a charged U and matching D were found, start the original binary
queue with the high labels U^n D and write phase equal to the first
digit of P. Every group of h sweeps would divide the population by
five and reproduce D whenever the current count was divisible by
five. One sweep after a checkpoint the write phase would match the
phase for an empty register exactly on multiples of five.
[Cut.sourceRead](../../../Rule30/BobbinLogicReturnCyclerTwinReader.lean)
proves that the first t samples would all match exactly when 5^t
divides n. This conditional result uses an external reader of
source sweep boundaries. A local signal and general live branching
would require further work.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinShort Rule30.BobbinLogicReturnCyclerTwinReader
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/duo_pressure.cpp -o /tmp/duo-pressure
/tmp/duo-pressure 5 16
python -m unittest tests.python.bobbin.test_bobbin_logic_return_duo_pressure
~~~
