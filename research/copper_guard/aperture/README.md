# Thirteen consecutive literal misses are optimal

[Reed](../reed/README.md) can test a four-bit input every eleven ticks.
The special case with seven fixed cells `0001000` followed by one raw bit
acts as a literal positive detector. On a low the gate reads `00010000`,
using increasing site order.

**At most thirteen such lows occur in succession at one gate.** This is
sharp for ordinary Rule 30. Every fourteen consecutive misses therefore
include at least one of the other fourteen rejected four-bit words.
A repeating feed must allow some change in the three cells immediately
before the flag, or change the sampling geometry.

This bound concerns the literal low encoding at the same aperture on the
same eleven-tick cadence. It leaves general Reed waiting and Wicket waiting
open. It gives no bound on universal computation or on the number of
misses when all fifteen rejected inputs are available.

## Upper bound

For fourteen visits the relevant ticks run from 0 to 143. Reed's western
invariant determines the bit immediately to the left of the aperture at
every one of those ticks. Starting at width zero, retain a list of possible
prefixes for each of the 144 times. Widen by one eastern cell, impose the
literal at every visit and filter against possible next rows. Allow either
value of the external eastern neighbour independently at each tick. Filter
backwards as well, removing candidates with no successor.

The kernel check permits extra states in two ways. It uses successor
membership masks modulo 8191, and drops a whole constraint if its list
has more than 56 candidates. Neither operation can reject a trajectory.
One list is empty at width 38 even with these relaxations.

* [Aperture](../../../Rule30/CopperGuardAperture.lean) defines the filter.
* [Mask](../../../Rule30/CopperGuardApertureMask.lean) and
  [Trace](../../../Rule30/CopperGuardApertureTrace.lean) prove preservation.
* [Check](../../../Rule30/CopperGuardApertureCheck.lean) proposes intermediate
  lists and proves every layer by kernel reflexivity. The resulting
  theorem `GuardAperture.blocked` uses only `propext`.
* [Limit](../../../Rule30/CopperGuardApertureLimit.lean) places every physical
  streak in the filter. Its theorem `aperture` uses the literal Reed head.
* [Witness](../../../Rule30/CopperGuardApertureWitness.lean) proves the exact
  maximum `sharp` and the moving fourteen-visit restriction `varied`.

## A row attaining the bound

Install the western Reed background and the following low-site-first
integer starting at site `81 + 143n` for any natural `n`.

```
0x47a495bf345d96522f9cecaf743b2408
```

Use zero padding through offset 315. All cells farther east are free.
SAT supplied a candidate and Lean checked it separately by ordinary
Rule 30 evolution. The first thirteen inputs are zero. Visit fourteen
reads 15, which still misses. The first acceptance is at tick 308 and
the first overlapping pair of zeros at stationary site 2 ends at tick
`479 + 286n`. The detector keeps working after the literal head changes.

[Python replay](copper_guard_aperture.py) uses exact sets without modular
hashes for the upper bound and replays the witness using the native runner.
[Tests](../../../tests/python/copper_guard/test_copper_guard_aperture.py) compare the Python and native
traces and change the remote location and eastern background.

```bash
lake build Rule30.CopperGuardApertureWitness
python3 -m research copper_guard_aperture
python3 -m unittest discover tests -p test_copper_guard_aperture.py
```
