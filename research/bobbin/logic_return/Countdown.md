# A uniform unary countdown would need an inverse

Suppose a fixed controller on each side of a register could consume
one of n repeated blocks every h sweeps and return to run again. The
[earlier affine bound](../logic_affine/README.md) rules this out for
bounded-size representations. What if the returned controller can
grow arbitrarily, provided its effect on every future write phase is
exactly the same as the original?

For every productive block and *every* n, including zero, such a
return implies that the binary source can **never empty**.
Furthermore the returned words on zero must eventually escape
every finite list of possible phase actions. This rules out a
draining zero case even with unbounded material left behind.
[Countdown.escapes and binary](../../../Rule30/BobbinLogicReturnEscape.lean)
give the results. The [CM2 construction](CM2.md) instead reads a
base-five digit and divides off a factor of five. Its recurrence
question is still open.

## Precise assumptions

Write a high-residue FIFO state as an initial cursor p followed by a
word. Fix p, left and right controller words L and R, and a repetition
unit U. Let A(n) have cursor p and word L Uⁿ R. Suppose that for every
n ≥ 0, h sweeps on A(n+1) yield cursor p and a word equivalent to A(n)'s
word. Equivalence means identical exit phases on all finite sequences
of entering phases. The actual sequence followed by each run is free
to depend on n. A productive U contains at least one residue other
than 3. If all residues are 3, already A(n+5) and A(n) have equivalent
actions regardless of the controllers.

## Why the empty register would compute inverse powers

1. Take any positive multiple m of 5ʰ. The phase action of Uᵐ fixes
   every history of length h. Thus A(n) and A(n+m) have identical
   write phases through one operation, even if their outputs differ.
2. Start at m and 2m and compare their first m operations. Since
   equivalence persists on every successor, all hm phases match.
   Right cancellation of phase actions shows that Uᵐ preserves even
   this long history at the register. The run at zero follows the
   same history. [Countdown.common](../../../Rule30/BobbinLogicReturnCountdown.lean)
   proves this step without assuming a controller schedule.
3. On this history the descendants of L, Uᵐ and R are some words
   a, d and b. At zero the output is ab. The outputs at m and 2m
   act like LR and L Uᵐ R respectively. Thus adb acts like LR
   and addb acts like L Uᵐ R. Since actions are invertible on
   finite histories, ab acts like L U⁻ᵐ R. The inverse denotes
   an inverse *action*. The actual output ab consists entirely
   of ordinary positive digits.
4. [Countdown.backward and distinct](../../../Rule30/BobbinLogicReturnInverse.lean)
   prove this equation and show distinct multiples m must give
   distinct actions. Otherwise some positive power of U would act
   trivially, which contradicts the [infinite order theorem](../logic_energy/README.md).
   A run that drains has only the empty word after its last high.

If positive extensions of L on the left and R on the right each act
like a power of U, the [inverse equation alone](../../../Rule30/BobbinLogicReturnAlignment.lean)
is impossible. Extend both sides and append enough copies of U to
obtain the identity action from a productive positive word.

## A finite witness for excluding every sweep cost

[Countdown.witness](../../../Rule30/BobbinLogicReturnCover.lean)
allows a separate, quick test. Choose an arbitrary phase history s
before L, and let t be the exit history from L. If L on s and R on t
have no productive descendants but some power of U on t does, no
uniform h can work. This comparison uses hypothetical entering phases
to refute an action equality. It does not supply any phases to a
running queue.

For L = 4, U = 0, R = 0, take s = 03012 and t = 04022. The descendants
of L and R are respectively 3 and the empty word. Two copies of U
yield 01. All digits here are high positions modulo five. This case
and a second example are checked in Lean.

The [search and independent replay](bobbin_logic_return_cover.py)
found witnesses for all 131,836 placements of a unit 0 among left
and right controller words of total length at most six. The longest
witness used thirteen sweeps and the largest tested power in a
successful witness had 625 copies. This enumeration is a Python
result. A failed search is inconclusive.

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_cover --bound 6
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cover
lake build Rule30.BobbinLogicReturnAlignment
```
