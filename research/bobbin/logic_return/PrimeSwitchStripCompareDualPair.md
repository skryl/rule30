# Two counts select a Toffoli update

A comparison of two unbounded counts selects one of two three-bit
records. The selected target is toggled precisely when both selected
controls are high. Four adjacent sites then contain the updated target,
the branch flag and an invertible encoding of the two controls.

Only the original finite patch is prepared. Each of the six data
inputs is a separate literal bit. The physical gates use the result
of the comparison and then the result of the preceding write.

## Encoding

Use blank exteriors. Put `1100100001` at sites −10 through −1.
The records in the table are written in increasing site order.
An overbar means logical complement.

| Record | First site | Six bits | Arrival |
|---|---:|---|---:|
| A | −26 − 32A | R̅ E P̅ 0 1 1 | 16A + 9 |
| B | −38 − 32B | U F̅ Q̅ 0 1 1 | 16B + 15 |

A and B are arbitrary nonnegative integers. The possible slots are
disjoint. The whole patch has width 38 + 32 max(A,B). Each record
depends only on its own count and its three bits.

The [layout and tails](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPair.lean),
[eastern boundary](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairField.lean)
and [packet flight](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairFlight.lean)
prove that either record crosses the long blank region with a period
dividing eight on its six leading sites. A fixed four-tick approach
then brings the nearer record to the gate. The other payloads are
outside the causal cone.

## The first local event

Watch site −3−t for its first high. Let T be that tick and i = −2−T.
[Pair.trigger and timing](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairSelect.lean)
give T = min(16A + 9, 16B + 15). The neighbouring site i holds
S = [B < A]. Ties therefore select A. Denote the selected triple
by (p,e,r), either (P,E,R) or (Q,F,U).

At T+1 site i−1 clears. The following local rows include two
successive operations on the selected bits.

| Tick | Sites | A first | B first |
|---|---|---|---|
| T+2 | i−2 through i+1 | p, 0, 1, 1 | p, 0, 0, 1 |
| T+3 | i−3 through i | NOT r, p XOR e, NOT p, 1 | r XOR NOT e, NOT e, p, 1 |
| T+4 | i−2 through i+1 | z, NOT (p XOR e), p, 1 | z, e, NOT p, 0 |

On both branches **z = r XOR (p AND e)**. At T+3 the third cell
is the output of the previous gate. At T+4 that cell serves as the
right input to the Rule 30 update writing z. The control bits need
a small branch-dependent decoding. The target is literal.

[Pair.headerAt](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairClock.lean)
establishes the boundary at contact.
[Pair.transfer and used](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairGate.lean)
give the physical rows and dependency.
[Pair.toffoli and localRead](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairSelect.lean)
give the local decoding and the inverse for the selected triple.

## What survives

The [two-window theorem](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairMemory.lean)
fixes A and B and takes the same four-site observation at **both**
record times, four ticks after each arrival. The pair of observations
distinguishes all 64 assignments of the six pins. The first observation
recovers the winning triple. With the eastern context then fixed, the
unselected pins reach the later observation on three neighbouring
right-moving rays, in triangular order.

[Pair.retained](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualPairRetain.lean)
also proves that the whole row distinguishes both counts and all six
pins jointly after any fixed number of ticks.

The second window uses the known input times. Its contents can depend
on the earlier record. Only the first operation has the fixed Toffoli
decoder and the single-cell arrival event. Another local test for the
later record, and an autonomous reload of the counts, remain open.

## Replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_dual_pair 128 127
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_dual_pair
```

The first command checks all 64 data assignments at the given counts
and counts distinct pairs of reports. Independent light cones are
batched into one native replay. The tests additionally check all the
pre-event samples and intermediate gates for representative rows,
including a scalar cross-check. The proofs quantify over all counts.
