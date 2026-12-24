# Testing the changed count by local contact

Two passive finite-state cursors start together at **−951**, at tick
zero. The first reports whether the rear count paid a debit and the
value of a guard bit. It subsequently decides whether the changed
front is zero. The second cursor supplies a reference only when both
occupy **exactly the same site on the same tick**. It never reads the
first cursor. Neither uses a supplied date, position, input size or
stopping distance.

[Zero test](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMarkMachine.lean) ·
[Equality test](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMarkEqual.lean) ·
[Guide](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMarkGuide.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_sweep_mark.py)

## Input and output

For n-bit i,j write p for the bit `j ≠ 0` and assume `i ≥ p`.
Use the [single walk](TWIN_GATED_PARITY_SWEEP.md) input with front
2i, rear j and guard c. **Flip just one extra bit of the initial
patch** at site −908−Jₙ₊₁. Its address is computed from the capacity
alone using the [bank taps](TWIN_GATED_PARITY_BANK.md). The same
western checkerboard and blank east suffice. No edits follow launch.

The first [edge packet](TWIN_GATED_PARITY_HEAD.md) gives p and c.
The second report is true exactly when `i−p = 0`. More generally,
moving the initial mark to Jₐ₊₁ for a ≤ n tests whether **all a
low bits** of the changed count vanish. A query for equality to a
specified n-bit constant u uses one additional bit of capacity.
Translate the front input i by `2^n−u` before doubling, keeping
the test width n. The changed low n bits vanish exactly for `i−p=u`.

## How the guide acquires the reference

A ray q is site `t−908−q` at tick t. If two initial rows first
differ at ray F and agree everywhere east, they keep doing so
forever in moving coordinates. The inputs to the toggle of F are
identical, so the difference persists. This is a comparison proof
of [one-bit propagation](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMark.lean).
The observer sees only one row.

The guide walks four sites west per tick. Starting on tick 16 it
checks the current site and four western neighbors against a five-bit
reference, reading low bit first. The expected numbers are
`12, 5, 24, 26, 4, 17`, then 10 forever. This reference is independent
of both counts. Its [finite proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMarkEarly.lean)
covers the launch and the unbounded checkerboard part.

At its first differing bit the guide retains only that bit's **offset
0 through 4 in the group**. It switches to moving one site east per
tick. It will stay at the group's easternmost ray indefinitely. There
are 27 search states and five locked states. The width is now represented
by position, even when the visible cells of that group change.

## Why the branch is exact

After its own first packet, the other cursor begins the usual westward
sweep. Both scans visit groups starting at rays 123, 128, 133 and so
on. The guide has already locked. Before the marked ray the observed
data are exactly those of the unmarked sweep.

* A mismatch before contact means nonzero.
* At contact, a mismatch **strictly before** the saved offset means
  nonzero. Anything else at contact means zero.
* Without contact or a mismatch the scan keeps going.

The first mismatch in the unmarked data is at Jₘ₊₁ when the changed
count is positive with least set bit m. It lies before Jₙ₊₁. If the
count is zero, no mismatch can occur before Jₙ₊₁. This explains
why even cancellation of a mismatch at the initial mark is harmless.
The [comparison proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParitySweepMarkCompare.lean)
also handles an early mismatch within the guide's own group.

## Forward checks and remaining issue

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_sweep_mark --full
```

The six-bit compact tests run 64 ordinary orbits. The guide locks on
tick 18 with offset two at the group beginning on ray 133. When
j=0 the changed count is 32. At tick 25,999 the cursors meet, but a
mismatch at offset zero wins. For j=62 the changed count is zero and
the report is true at their meeting on tick 25,054.

This is a finite observer with an unbounded spatial separation between
its two cursors. The final width comparison uses local contact between
them. Rule 30 does not sense this contact or route the answer to another
debit. The result is a test of one computed value, with no claim of a
universal instruction loop or a source halt signal.
