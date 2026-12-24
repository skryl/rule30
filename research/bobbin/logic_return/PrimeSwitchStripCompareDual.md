# Two four-cell records, one comparison and a rearmed gate

Two independent counts A and B determine which of two independent
literal pins P and Q reaches a gate. If A ≤ B the answer is P.
Otherwise it is Q. An event is a **single high on one prescribed
west-moving line**. No external parity clock, comparison of past
histories or execution deadline is needed to recognize the event.

The previous [generated-word comparison](PrimeSwitchStripCompareRace.md)
required an exponential input preparation. Here the whole patch is
20 + 8 max(A,B) cells wide with zeros on both sides. Both records
use fixed words. Only their locations depend on the counts.

## Layout

Start with `1100100001` at sites −10 through −1. Place the two
four-bit records in increasing site order as follows.

| Record | First site | Bits | Arrival |
|---|---:|---|---:|
| A | −16 − 8A | P 0 1 1 | u = 4A + 5 |
| B | −20 − 8B | (NOT Q) 0 1 1 | v = 4B + 7 |

The possible slots are disjoint, even for equal counts. Each change
of a payload affects exactly one initial bit. No numerical search,
precomputed outcome or in-flight operation is part of the encoding.

[Dual.stored, leftRecord, rightRecord and tails](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDual.lean)
prove the layout. [Dual.openField and terminalField](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualApproach.lean)
give the two neighbours east of the leading high. They are 00 during
the long approach, then 11, 00, 11, 00 during the last four ticks.
[Dual.landed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualFlight.lean)
shows the first record arrives with its original physical payload and
three highs, independently of the farther record.

## Decision and reuse on the same cells

Let T be the tick of the first high at site −3−t. Put i = −2−T.
T is min(u,v), so the earlier record decides the comparison. Write
R = [B < A] and W = P for an A arrival, W = NOT Q for a B arrival.
Here are the actual cells around the gate.

| Tick | i−4 | i−3 | i−2 | i−1 | i | i+1 |
|---|---|---|---|---|---|---|
| T | W | 1 | 1 | 1 | R | 1 |
| T+1 | | | | 0 | 0 | NOT R |
| T+2 | | | NOT W | 0 | NOT R | 1 |
| T+3 | | | | W XOR R | | |

The old source at i receives the complemented comparison. Its
neighbour at i+1 has returned high. Site i−1, the trigger, is
cleared and reused as the output of the next Rule 30 gate.
That gate takes NOT W and NOT R as operands. Its result is P or Q
as specified. Blank entries in the table are unconstrained.

* [Dual.restore and reuse](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualReload.lean)
  prove the two-tick return and the following operation.
* [Dual.event, select and sameCell](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualSelect.lean)
  prove the local trigger and physical output for every A, B, P and Q.
* [Dual.pins and retained](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualRetain.lean)
  show the four input values remain jointly recoverable from the full
  row at any fixed time.
* [Dual.twoReads](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDualLater.lean)
  shows changing the unselected pin leaves the answer fixed and flips
  the subsequent output on the same moving line at max(u,v)+3.
  The later output need not equal the unselected bit.

## Independent checks

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_dual 513 512
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_dual
```

The native replay checks every pre-event sample, the landing,
clearing, reuse and later sensitivity against the initial bits.
The Lean results cover unbounded counts.

The gate is rearmed for its next operation. Reuse of the two unbounded
count encodings themselves is open. Distinguishability of the full
row does not furnish a local inverse reader or a universality proof.
