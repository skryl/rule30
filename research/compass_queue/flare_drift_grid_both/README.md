# One reader for the short mark, long mark and live tape

Use cyclic appendants **(0, 01)**. Start with m+1 copies of 01. Up to
one pair, at zero-based index i, may be 10 or 11. There are **2m+2
different first alarm dates** and one forever quiet input at each width.
All use the same site, the same periodic tails and the same patch size.

Observe consecutive zeros at **site 2** from tick zero. In a terminating
run the first such pair ends at 1194+858L where L is the first empty
command. This equivalence is proved for the whole family in
[Grid.intrinsic](../../../Rule30/CompassQueueFlareDriftGridRun.lean). The
detector needs no clock, command readout, width or late intervention.

| Pair at i | What the pair writes | First empty L | Example | Tape after command 6 | First 00 |
| --- | --- | --- | --- | --- | ---: |
| 01 | 01 | never | 010101 | 010101 | none |
| 11 | 001 | 5m+6+2i | 011101 | 0100101 | 16,638 |
| 10 | 0 | 5m+3+2i | 011001 | 01001 | 14,064 |

Run `python3 -m research compass_queue_flare_drift_grid_both 011101` for every
command in the second example. At command 8 (tick 8058), the regenerated
001 reaches the front. The third example has a single generated zero
in that position. [Grid.front](../../../Rule30/CompassQueueFlareDriftGridRun.lean)
gives both queues before and after the next consumption at every width.

## Wiring

For each input pair (a,b) at i, copy b to 597+429(5m+3+2i) and the
complement of a to 597+429(5m+6+2i). These locations are all distinct.
The [installer](../../../Rule30/CompassQueueFlareDriftGridBoth.lean) uses a patch
of 429(7m+7)+2 cells starting at 597 on the common period-143 background.
It makes one pass over the pairs. A 01 leaves both sites high. A 11
lowers the second site in this list. A 10 lowers **both** sites.
Thus changing 01 to 11 and then 11 to 10 costs one physical bit each.
The [first low takes priority](../../../Rule30/CompassQueueFlareDriftGridLead.lean)
by the [propagation theorem](../../../Rule30/CompassQueueFlareDriftGridDate.lean).
The later request cannot advance or cancel the first arrival.

## Optional full tape display

[Read one row](../../../Rule30/CompassQueueFlareDriftGridRead.lean) starting at
tick 1194. No initial tape, command index or history is supplied to this
reader. It needs the width m+1. When site 0 is high, look for the first
low among sites 2+429q for q from 0 through 7m+6.

* If a low is found, q is the number of remaining commands. Site
  6+429q contains the phase z. The parity of q+z matches m for a
  [long mark](../flare_drift_scan/README.md) and differs for a
  [short mark](../flare_drift_grid/README.md). These values determine
  the complete tape. The next sample is 858 ticks later.
* If all are high, read the full live tape in phase zero. Advance by 857
  ticks. If site 0 itself is low, read the live tape with the leading
  zero removed, in phase one. Advance by 859 ticks.

[The sampler](../../../Rule30/CompassQueueFlareDriftGridLive.lean) and
[its correctness proof](../../../Rule30/CompassQueueFlareDriftGridRun.lean)
cover every live step and every marked step through the empty row.
[Replay](compass_queue_flare_drift_grid_both.py) samples ordinary
Rule 30 first. It compares the decoded states with an independent tag
computation afterward. [Tests](../../../tests/python/compass_queue/test_compass_queue_flare_drift_grid_both.py)
cover the three cases and their physical differences.

The spacing encodes the closed forms for one exceptional pair.
The moving wave carries a compressed state. The optional display expands
it into a tape. Independent rewrites of arbitrary generated words and a
general cyclic tag halt detector remain open.
