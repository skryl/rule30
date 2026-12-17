# Shared contact blocks for an unrestricted OR

Use one block per input bit, in order. Every subset of the blocks can
be active. **Site zero reports if and only if at least one bit is high.**
On the very same Rule 30 row, the fixed eight-rule Latch reaches its
terminal cycle exactly in those cases.

[Fan-in](../fan_in/README.md) assigned a separate repeated block to
each contact. Here one local 548-cell block per bit supplies both the
physical marker and the length change used by the Latch. The complete
encoding is linear in the number of bits. The [support proof](../../../Rule30/TrackChimeFuseSupport.lean)
shows that every site outside the declared contact positions is identical
for any two inputs of the same length.

This is still an input prediction. [Lean proves](../../../Rule30/TrackChimeFuseAlarm.lean)
that the stationary observation completes before any scheduled moving
command read. The initial contact already contains enough information
to send a marker. Reliably coupling a late halt from the general
computation remains open.

## What changes in a block

The literal header `1001` starts at 73. Block i, counting from zero,
starts at 77 + 548i. An inactive block is four periods of the
[steering background](../../quick_library/steer/README.md). A high bit clears the
following sixteen offsets in that block.

```
14 18 22 26 30 34 62 74 82 90 102 106 110 118 122 138
```

[These are all the changes](../../../Rule30/TrackChimeFuseCells.lean). All
sixteen are selected by the first Latch sweep pair. The physical
launch needs only the leading portion. A 62-cell window beginning
26 sites before the first active block suffices for the
[local motion proof](../../../Rule30/TrackChimeFusePlace.lean).

Let Q = 91 + 548i for the first active block. At tick 20 a complete
westbound marker appears at Q − 2. Later blocks cannot stop it.
With all blocks inactive, the guard at the far end travels east
forever and site zero stays exactly 137-periodic.

The [station](../../quick_library/steer_signal/README.md) tests for 1 at t and
zeros at t + 1 and t + 11, every tick, all at site zero. The first
completion is between Q and 68 + 65 ⌊(Q − 5)/19⌋. An arbitrarily late
last-block activation has an [identical local history](../../../Rule30/TrackChimeFuseWait.lean)
to the silent run wherever site plus tick is less than Q.

## What the eight-rule machine computes

The fixed [Latch](../../double_relay_bobbin_track/latch/README.md) payload consists
of 31 zeros followed by `10`. For n contacts choose the least power
of two R strictly larger than 33n. The [complete literal input](../../../Rule30/TrackChimeFuseLayout.lean)
has length 2880R − 1323 − 9372n. The guard, remaining input digits,
table header and both exterior words are independent of the active set.

1. Two sweeps select offsets 2, 6, 10 and so on, prepend a zero, and
   emit a single zero for zero or the payload followed by zero for
   one. Clearing the sixteen sites reduces a block's contribution
   from 2,480 cells to 1,952.
2. Both versions have [zeros on the sampling grid](../../../Rule30/TrackChimeFuseCode.lean).
   The next four sweeps halve the result, retaining one in sixteen
   positions. With k active blocks, the [entire remaining word](../../../Rule30/TrackChimeFuseResult.lean)
   has length 45R − 33k and its sole one is at 42R − 33k. Each
   active block has shifted the same trailing one left by 33 places.
3. With k = 0, halving removes the factor R. The 45-digit word with
   a one at position 42 returns in two sweeps forever.
4. With k positive, set d = 33k. While d is even the width and
   position formulas persist with R and d divided by two. Since
   0 < d < R, d becomes odd while R is still even. The next halving
   [erases the only one](../../../Rule30/TrackChimeFuseParity.lean). The
   remaining zeros converge to a singleton.

Thus three highs ten commands apart in the external moving reader are
equivalent to the fixed station's report on every encoded input.

## Replay

```sh
lake build Rule30.TrackChimeFuseWait
make orbit_fast
python -m research track_chime_fuse
python -m unittest discover -s tests -p test_track_chime_fuse.py
```

Raw replay checks all sixteen four-bit vectors of length 698,469
literal digits. The first completions for `1000`, `0100`, `0010` and
`0001` are 304, 2,190, 4,073 and 5,944 ticks. The proof covers all
lengths, all combinations and unbounded time.
