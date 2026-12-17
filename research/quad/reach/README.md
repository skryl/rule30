# Routes from arbitrarily distant records to the fixed detector

Every earlier answer of the [272-tick station](../station/README.md) has a
path of active local comparisons to every sufficiently late reading at
**the original site 1**. A separate diagnostic can use this path to
reverse the detector. Start by flipping one distant record. After that,
the diagnostic can only restore ordinary values at sites **strictly
above 1**. The detector changes and the controller is ready for the
next round.

The restorations are external interventions. A single undisturbed
perturbation can cancel before reaching the detector. The
[two-record XNOR](../remote/README.md) proves a specific return without any
intermediate corrections. Extending that stronger guarantee to unbounded
distances remains open.

## See a cancellation

Run `python3 -m research quad_reach --check`. The example starts with input
00 of the XNOR test. Its first answer is at site 1 at tick 35.
Changing that answer changes site 1054 at tick 1088 by an uninterrupted
rightward ray. Now start separate comparisons at tick 1088.

| Action at site 1054 | Suppressions | Site 1 at tick 4387 |
| --- | --- | --- |
| None | None | 0 |
| Flip | None | 0 |
| Flip | On the chosen route | 1 |

The last run restores 4,614 cells over 2,415 ticks. No tick uses more
than five restorations in this example. At tick 4624 the entire left
controller and the new carrier are ready. In another case,
`python3 -m research quad_reach --boundary 2 --visit 12`, the isolated flip
alone reverses the answer.

The Python search looks for short routes on the actual row. It can fail
if asked for an early visit. The theorems guarantee paths after explicit,
conservative deadlines. No comparison is part of the ordinary orbit.

## A local fact for arbitrary Rule 30 rows

A link from site a at tick s to site b at tick t means that changing
only a and running freely for one, two or three ticks changes b.
For an inward path, a is either b or b+1. Each test uses the ordinary
row at its own start time.

For any site j the following implications hold.

* Every reading at tick 3 or later has an incoming link.
* If j is zero at tick s, every reading there from tick s+5 onward
  has an inward path from site j+1 beginning at or after s.

Lean checks the first claim at tick 3 and the second at delays 5, 6
and 7. The check covers all 32,768 possible fifteen-cell cones in
parallel. For a longer delay, take an incoming link. Either it starts
one site higher, or it starts at the same site and leaves at least
five ticks for the inductive argument.

Every stationary round begins with an equal pair at sites −1 and 0.
A column high for h+1 ticks would force a length h+1 alternating
segment ending at that site on the first row. Therefore, starting at
any time s, site 1+i must be zero by tick s+i+273. The two local facts
give a path from site 1+n, starting at or after s, to **every** site 1
reading at time at least

    s + n(n + 555)/2.

In particular these can be detector ticks. The path visits each
intermediate site.

## Starting from an exact record

At tick 272m the kth answer, k<m, has a record at

    1 + 272m − (272k + 35).

The record has a direct causal test. Reversing the answer at its
original tick changes the record and leaves all sites farther right
unchanged. Between observations its literal value can evolve.

Starting from that precise site and tick, travel outward along
right-moving rays. The rightmost black cell stays on one ray forever.
Every ray strictly behind it has zeros with bounded gaps. If a ray
were high for h+1 ticks, its next h neighbors on the right would have
to be zero at the beginning. This would contradict the rightmost black
cell for sufficiently large h. A zero on the neighboring ray permits
a one-tick transfer to the same physical site, reducing the ray
coordinate by one.

At most three such transfers suffice to make four consecutive ray
coordinates available. A backwards inward path crosses this strip
because each of its links can change the ray coordinate by at most
four. This joins the chosen record to the fixed detector. For any
finite set of earlier records, a common late read works for each in
a separate comparison.

## What the suppressions do

A comparison starts with a single flip. Each subsequent command takes
one Rule 30 step and either does nothing more or keeps a selected
site and restores ordinary values within four cells on either side.
It can restore at most eight positions and always skips sites at or
below 1. Applying the same commands with the ordinary starting bit
leaves the entire ordinary row unchanged.

During a one- to three-tick link there are no intermediate commands.
At its end the light cone bounds all other differences. A restoration
leaves just the changed destination. Above site 4 this works along
the general paths. For the final part, the actual controller permits
only 28 nine-bit prefixes at tick 27 of a round. Five short routes
cover them, all beginning at site 5. The final four to six ticks are
ordinary Rule 30. They change the sample and leave the left half-line
including the marker unchanged. Another 237 ordinary ticks restore
the controller with the opposite return bit.

## Lean entry points

Import `Rule30.Quad.Reach`. All names below are in
`Rule30.Quad.Reach`.

| Module | Results |
| --- | --- |
| ReachLink | `Link`, `Path`, `Path.visit` |
| ReachCone, ReachLocal | `Cone.first`, `cross` for every Rule 30 row |
| ReachStation | `quadratic`, `to_alarm`, `unbounded` |
| ReachRay, ReachRecords | `straight`, `spread`, `fixed_destination`, `archive`, `distant` |
| ReachTest | `Test.suppressed`, `Test.fixed`, `Test.ordinary`, `Test.along` |
| ReachMask, ReachReceiver | `Test.possibilities`, `Test.receiver` |
| ReachAlarm | `Test.Comparison`, `Test.from_site` |
| Reach | `Test.fixed_input`, `Test.from_record`, `Test.all_records`, `Test.unbounded` |
