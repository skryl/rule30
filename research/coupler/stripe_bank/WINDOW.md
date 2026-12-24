# A clock bit chooses whether a second bit survives

Change only two initial cells, Q at site 30 and R at site 118.
All other cells are identical. Follow the western copy of R at
site 118−t. Two runs with different R give opposite readings

* at every tick through 44, for either value of Q
* at every subsequent tick if Q is high.

If Q is low, at tick 45 the readings become equal and stay equal
forever. Every cell farther west also agrees. The eastern copy
at 118+t still carries R on every tick, with alternating polarity.
With one more high at site 122, [another western ray](FORK.md)
carries R indefinitely even after the local erasure.

## Four inputs, one physical operation

| Q | R | Ray 117 at 44 | Ray 118 at 44 | Ray 118 at 45 | Western readings after 44 |
|---|---|---|---|---|---|
| 0 | 0 | 1 | 1 | 0 | Same for either R |
| 0 | 1 | 1 | 0 | 0 | Same for either R |
| 1 | 0 | 0 | 0 | 1 | Opposite for either R |
| 1 | 1 | 0 | 1 | 0 | Opposite for either R |

Here ray j denotes site j−t. At tick 45, site 73 holds
**Q AND (NOT R)**. At tick 44 a high on ray 117 forces the
OR in the next Rule 30 update to be high independent of the old
target. The low case retains the distinction. The [proof](../../../Rule30/CouplerStripeBankWindowErase.lean)
combines an exact 45-tick cone with a permanent clock invariant and
the causal bound on information moving west.

The [119-bit patch](../../../Rule30/CouplerStripeBankWindowPins.lean)
is packed from site 1 in the low bit of

```text
0x42fd60f56377f6daf2ecc4c022a0a2 + Q × 2^29 + R × 2^117
```

To its west, the sites −28 through −1 contain the repeated carrier
`0111111001001101101000110000`. Check the exact alignment by the
formula below. To its east all sites are zero.

```text
x(j) = bit (j mod 28) of 0xc5b27e     for j ≤ 0
```

The [two directions](../../../Rule30/CouplerStripeBankWindowKeep.lean)
are on the same orbit. Each of the four inputs starts the
[sequence of nonlinear writes](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankTrio.md)
at unbounded ranks. That statement alone does not propagate a
freely programmable operation along the entire sequence.

## Why 44 ticks

The first two clock rays are 88 sites apart. A signal moving east at
one cell per tick closes two cells per tick on a register moving
west at the same speed. Tick 44 is the first possible contact. This
distance is also forced by the particular clock invariant.

Consider two receivers whose whole western initial halves agree.
The two next eastern cells, followed eastward, agree on all ticks
before the earlier transfer at t. If one transfer installs rank n
at t and the other installs rank m at u ≥ t, then

```text
tap(m) − tap(n) = 2 (u − t)
```

The [clock origin](../../../Rule30/CouplerStripeBankWindowMark.lean)
has a permanent first difference from the period-28 carrier.
[Common history](../../../Rule30/CouplerStripeBankWindowMeet.lean)
makes the two rows agree far enough west to pin down that origin.
This explains the [timing dependence](../../../Rule30/CouplerStripeBankWindowCost.lean)
of the [literal loader](LINK.md). For a fixed program, spacing,
rank and lower word, exactly the count pairs with equal minima
give identical western receivers. Even [allowing either of the
first two ranks](../../../Rule30/CouplerStripeBankWindowFixed.lean)
cannot admit two different minima. Its time changes in multiples
of six, and 44 is not one.

## Reusing the same moving line

A second family [prepares the intervening clock cells](../../../Rule30/CouplerStripeBankWindowArm.lean)
according to Q. In this family the western part through site 29
is identical across all four input pairs. Cells between the two
taps can vary with Q. For every t the
same eastgoing line passes through ray 30 at tick t and ray 118
at tick t+44. Both contact pairs end in a high bit. Write A and B
for the two initial readings on those rays at tick t.

```text
ray 30 at t+44    = NOT A
ray 118 at t+44   = B XOR A XOR sign(t)
sign(t)           = 1, 0, 1, 1 repeated from t = 0
```

[All four combinations](../../../Rule30/CouplerStripeBankWindowSharp.lean)
of the two contact readings occur across the same four initial rows
for each t. [Pair](../../../Rule30/CouplerStripeBankWindowPair.lean),
[Cross](../../../Rule30/CouplerStripeBankWindowCross.lean) and
[Phase](../../../Rule30/CouplerStripeBankWindowPhase.lean) derive
the update and sign at every tick. The line's starting position
varies with t. The result does not implement a clock that can
choose a new arrival date on demand.

## Replay

```sh
lake build Rule30.CouplerStripeBankWindowSharp Rule30.CouplerStripeBankWindowKeep Rule30.CouplerStripeBankWindowPhase
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_bank_window
python3 -m research.coupler.stripe_bank.coupler_stripe_bank_window
```

The [tests](../../../tests/python/coupler/test_coupler_stripe_bank_window.py)
check both families and compare the [native and scalar replays](coupler_stripe_bank_window.py).
All changes are to the initial patch.
