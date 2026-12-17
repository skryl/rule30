# An unbounded train of physical borrow commands

[Remote debit](../debit/README.md) can run indefinitely on a
single ultimately periodic row. Its live borrow can affect infinitely
many later commands. A nonzero operand ends this influence at an exact
point.

## Exact dependence

Let a block have input phase $q$, command polarity $d$ and numeric
value $v$. The written command is $d$ XOR $q$. A zero command
debits the block, a one holds it. The next phase is the command
when $v=0$ and one otherwise.

Compare two valid entries with the same lower tape and opposite
signals. At the $n$th following block, the actual commands differ iff
the first $n$ blocks of the suffix all have value zero. The measured
operand literals are always equal. For nonempty blocks the updated
words differ at exactly those same indices. Thus a first nonzero block
still gets distinct instructions, then the subsequent commands and
arithmetic agree again. This is coalescence of the observed computation
only. The raw rows can retain other differences.

In the [watch](../../../Rule30/DoubleTapePentRewriteWatch.lean) construction,
the exact same condition describes all times when the outputs of the
two stationary detectors disagree. The condition holds for arbitrary
even-width blocks and polarities within a fixed duration budget.
In particular it applies following an intervention in one output digit
of an active zero pair, with no changes elsewhere.

## A single periodic example

Use two-bit zero pairs, gap 9 and repeating command polarities 0,1,1.
The detector parameter is 4. Every interval takes 9694 ticks, including
5656 for the marker. The west is ultimately periodic and the east
blank beyond site 21. The enabled initial row and its complementary
initialization differ only at −2.

The enabled row reports at the beginnings of intervals with index
0 or 1 modulo 3. Its written commands at site −12, 5666 ticks into
each interval, repeat 0,1,0. The actual updated words are 3,0,3.

At any tick $5828+29082k$ for natural $k$, flip the updated high
digit at site −78. Resume ordinary Rule 30. Every subsequent
command and updated word changes. The alarm disagreements occur
at exactly the ticks $3866+9694n$ relative to the intervention,
for all natural $n$. This holds for a single unbounded continuation.
The circulating information is one bit. The block literals and
polarities are still supplied, and no updated register is recycled.

## Verification

```sh
lake build Rule30.DoubleTapePentCarryCycle
python3 -m research double_tape_pent_carry
python3 -m unittest discover -s tests -p 'test_double_tape_pent_carry.py'
```

The namespace is `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit`.
[Flow](../../../Rule30/DoubleTapePentCarryFlow.lean) proves the exact separation
law. [Flow.Strike](../../../Rule30/DoubleTapePentCarryStrike.lean) starts the
comparison at a high data write. [Cycle](../../../Rule30/DoubleTapePentCarryCycle.lean)
proves the explicit repeating example in `periodic`, `pulse`, `command`,
`word`, `last`, `commands`, `data` and `differences`.

Python installs finite watch patches and checks the corresponding
observations through their final opening. The infinite trajectory
and its eventual periodicity are proved in Lean.
