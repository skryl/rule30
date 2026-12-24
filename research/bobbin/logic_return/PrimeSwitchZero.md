# Full zero on an arithmetic pass

[West.witnessed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchWitness.lean)
combines the [two-operand machine](PrimeSwitchOperand.md) with a
[west-edge certificate](PrimeSwitchAnchor.md). At any chosen rank
and width, the finite window and accepted words are fixed before the
two operands are given. The detector moves one site west per tick.

[West.exact_zero](../../../Rule30/BobbinLogicTailPrimeEpochSwitchZero.lean)
gives an equivalence at **every physical tick**. A match occurs
exactly on a scheduled sample with high operand $y=0$. In particular,
[West.decrement](../../../Rule30/BobbinLogicTailPrimeEpochSwitchWitness.lean)
distinguishes decrementing 1 from decrementing every larger natural.
The comparison checks a list of dates in the reference evolution.
The arithmetic circuitry itself still reads parity.

The compiler starts directly at the first sampled state and moves
the patch by a multiple of twenty. Both exterior phases are preserved.
The arithmetic taps move with the translated patch, while the detector
needs no information about that translation.
[West.sampled](../../../Rule30/BobbinLogicTailPrimeEpochSwitchWest.lean)
connects the physical sites to the unchanged arithmetic model.

## Why the list is finite

At width $m$, the high operand has the form
$y=\lfloor n/2^m\rfloor+b(n\bmod 2^m)$, where $b$ is a bit.
Zero requires $n<2^m$. After each sample $n$ increases by one.
[West.deadline](../../../Rule30/BobbinLogicTailPrimeEpochSwitchZero.lean)
therefore limits every possible zero to the first pass.

This makes the detector large. In the three-bit example, decrementing
1 at $x=6$ reaches the reference count 7. Its reference date is
$510\cdot12288=6{,}266{,}880$ ticks, giving a window of 137,871,421
sites. The [smaller native certificates](PrimeSwitchAnchor.md) test
the clock construction. They do not replay this full-size comparison.

The result supplies a passive test for this restricted register.
The dates are bounded, and no signal returns to alter its lower
instructions. General conditional zero branching and unrestricted
halting remain open.

~~~sh
lake build Rule30.BobbinLogicTailPrimeEpochSwitchWitness
~~~
