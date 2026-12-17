# A stationary readout of edits at arbitrarily late DECJZ visits

For any finite [stored table](../counter_stored/README.md),
initial state and prefix length n, translate its ordinary finite
Rule 30 seed left by a computed distance. One fixed origin now
receives signals from **every DECJZ through visit n**. Number
visits starting at 0. At each associated arrival the unedited bit
is 0. Flip the actual gate at its post-write date and its own
arrival becomes 1. The entire raw history at every site from 0
rightwards agrees until that tick.

This is a separate intervention for each chosen gate, keeping
the same initial seed. The same edit also changes the decoded
continuation whenever the two machine outcomes differ. The
[walker](../counter_walker/README.md) still follows that
continuation forever. To allow arbitrary translations, first shift
each incoming crop right by its own radius. No translation distance
is supplied to the walker or stored across ticks.

A second calibration focuses on a selected DECJZ. It gives uniform
ones beside the detector, producing **111 on the ordinary row
and 011 after the flip** at the specified tick. A longer detector
word excludes all earlier hits. For some depths, a finite
program-independent check certifies 011 itself has no earlier hit.

The signal identifies a gate intervention. Its calibrated value
on the ordinary trajectory is independent of the DECJZ outcome.
A one-cell sample can fire between slots and the three-cell guard
can fire earlier at other depths. The results give no general
exclusion after the selected deadline. The separate exact gated
halt equivalence still requires the external walker.

## Universal calibration

Let D(j) be the distance from the marker to the rightmost change
after 2ʲ ticks, in the right-moving frame. Adding 2ʲ to a marker
phase flips that ray and leaves every ray above it unchanged.
The phase law follows from left permutivity of Rule 30.

Let a be the absolute marker phase at the initial launch and s the
initial pivot index, both computed from the ordinary input. At
visit i the active pivot index j has increased by one or two per
instruction. Thus j≤s+2n=J for the entire prefix. Equality j=s+2i
holds for odd label counts or whenever 2(M+i)+4≤N, where M is
the initial register total and N is the packed program size. An
unreachable HALT can always give an odd-size presentation.

Set H=4(J+1)+4. The width bounds ensure 2ᴴ is larger than the
entire prefix duration, initial phase and required travel margin.
No later labels or registers enter the calculation.

* **All visits.** Compute a universal phase b, starting at 0.
  For j=0 through J inspect the marker at ray −D(j) at phase
  b+D(j). If high, add 2ʲ to b. The new bit is low and every
  earlier slot is preserved. Translate the initial launch left by
  L=2ᴴ−a+b. The arrival for pivot j is L+D(j).
* **Selected guard.** Take D=D(J) and L=2ᴴ−1−a−D. At the tick
  L+D, every site 0 through D is high. At the next marker phase
  the corresponding rays below the right edge must be blank.
  Inverting that single update gives the contiguous ones. The
  claim about the selected edit requires its actual index to be J.

At tick r, the gate at ray −d is physically at r−L−d. Its flip
stays the rightmost difference, advancing one site per tick to
arrive at the origin at L+d. This also proves every earlier
detector bit is unchanged.

## Excluding earlier hits

For the selected guard, the word 0 followed by D ones cannot
occur earlier because the right edge has yet to reach site D.
For a shorter word 0 followed by w ones the exact check uses a
triangle of D+1 bits. Begin with the all-one suffix at the deadline
and undo one moving-frame step at a time from the right edge.
At u ticks before arrival the origin has depth D−u. Before the
D-tick window, every watched site is blank.

The certificate depends only on D and w. Lean checks that at D=43
the word 011 cannot hit earlier. At D=39 it can, but 01111 is
clear through the preceding tick. These are finite guard results
for the indicated depths. The universal longer guard does not
need a search.

## Replay

```sh
lake build Rule30.CompassGrowthCounterGuardCheck
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_guard.py'
python3 -m research compass_growth_counter_guard 2
python3 -m research compass_growth_counter_guard 2 --wide
```

For DECJZ X looping on nonzero, HALT on zero, and (X,Y)=(2,0),
the first command-line example receives edits at distances
36, 39 and 43 beyond the translation. In the second calibration,
the third gate is at tick 4854739968679767900167. Its flip sends
011 to the detector at tick 75557759325085705371632 and changes
the target PC from HALT to the loop.

Python computes marker distances and phases from exact clipped
orbits. It separately evolves each changed post-write crop to the
detector, reducing time modulo its upper-suffix period. The
rightmost changed bit has the same period as the original crop
since its difference persists. A second calculation inverts the
all-one triangle to check the complete selected guard history.
Lean proves the general conditional checks. The numerical pivot
distances in this example come from the Python replay.

The common namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard`.

| Theorem | Guarantee |
|---|---|
| [dark and white](../../../Rule30/CompassGrowthCounterGuardPhase.lean) | Universal low slots and contiguous guard |
| [range, location, located and room](../../../Rule30/CompassGrowthCounterGuardDate.lean) | Program-independent address and date bounds |
| [gate and response](../../../Rule30/CompassGrowthCounterGuardEdit.lean) | Actual physical intervention and first changed observation |
| [slots and prescribed](../../../Rule30/CompassGrowthCounterGuardSlots.lean) | Common translated launch for the full prefix |
| [fixed and guarded](../../../Rule30/CompassGrowthCounterGuardWord.lean) | Three-cell comparison and longer first-hit detector |
| [equivalent](../../../Rule30/CompassGrowthCounterGuardCrop.lean) | Gated halt equivalence after recentering |
| [ordinary and observed](../../../Rule30/CompassGrowthCounterGuardInput.lean) | Uniform binary input and continuation on the edited trajectory |
| [certified, early_hit and early_free](../../../Rule30/CompassGrowthCounterGuardCheck.lean) | Exact earlier-hit criterion and a three-cell first-hit certificate |
