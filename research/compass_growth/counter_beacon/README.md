# A stationary detector for the first DECJZ gate

A sparse input of **four occupied sites** suffices for any finite
two-counter table and any starting PC, X and Y. The occupied span
can be very large. Let A be the selected register, X or Y, and
choose any nonnegative delay t.

* At physical tick 1 a DECJZ writes its decision at site +t.
  The new bit is 1 exactly when A is zero.
* The stationary detector at site 0 is dark until tick t+1+2A.
  Its bit at the earlier deadline t+1 equals the DECJZ decision.
  The first arrival time measures the entire selected register.
* Flipping only that written cell at tick 1 flips the raw detector
  bit at the deadline and selects the other DECJZ outcome. The
  [stored-table walker](../counter_walker/README.md) follows
  the chosen continuation forever, preserving the initial program
  and inactive register across the decision. With distinct jump
  labels the successor PC changes in both zero and nonzero cases.

The chosen delay does not require evaluating the source machine.
This differs from the [input timer](../counter_delay/README.md)
because the detected bit is produced by a live instruction. The
proof covers the first gate. For positive A the same raw detector
lights later. Its deadline reading is a zero test, and the gated
alarm for arbitrary later halts still needs the external walker
and full-crop calculations. A stationary all-time halt detector
for general two-counter programs remains open.

## Four sites

Write M=X+Y. Let Q be the [packed program and PC](../counter_stored/README.md)
and N its bit capacity. Choose

```text
L = max(2M+4,N)
w = max(0, floor(log₂ t)+1−L)       with log₂ 0 taken as 0
d = 2M+6
B = 2^(w+L+1)
H = B³ + QB² + MB + d
W = w + 2(BH + M−A+2)
R = t + w + d − 1
F = t + 1 + 2A
```

The four sites in increasing order are R−W, F, F+1 and R. Outside
them the row is blank. The first and last sites set the width W,
which decodes the stored program, total M, address and tip. The
pair gives a gap of exactly 2A+1 after the address, two cells to
the right of the address at zero. This even distance to the pair
puts the DECJZ write on the leftmost front when the test succeeds.
The register choice, the INC output and the HALT convention all
match the [ordinary table interpreter](../counter_table/README.md).

Since R−W < −F, every site in [−F,F) is blank. The front starting
at F travels left one site per tick until it reaches the origin.
Immediately after tick 1, the interval [−t,t) is still blank.
Either value written at +t therefore travels to 0 without masking.
That very same site belongs to the co-moving suffix read by the
interpreter. A changed bit alters the continuation without changing
the measured header or the recovered initial operands.

## Verification

```sh
lake build Rule30.CompassGrowthCounterBeaconClock
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_beacon.py'
python3 -m research compass_growth_counter_beacon 3 1 --delay 7
python3 -m research compass_growth_counter_beacon 0 1 --delay 7
```

The example has a DECJZ X looping on nonzero and entering HALT on
zero. From (3,1) the deadline is 8 and the ordinary first light is
at tick 14. Flipping site 7 at tick 1 gives first light at tick 8
and changes the target from the loop with (2,1) to HALT with (3,1).
From (0,1) the same edit suppresses the ordinary hit at tick 8 and
takes the nonzero branch with saturating subtraction.

Python evaluates raw physical light cones and the post-write
decoder on original and edited rows. It also checks full finite
patches for small inputs. It stops after the first decision and
detector measurements. The new sparse geometry can trigger the
expensive fresh calibration. Lean covers all later observations.

The common namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Beacon`.

| Theorem | Guarantee |
|---|---|
| [shape, room and live](../../../Rule30/CompassGrowthCounterBeaconInput.lean) | Exactly the four stated sites and a valid stored launch |
| [first_light and deadline](../../../Rule30/CompassGrowthCounterBeaconPulse.lean) | First raw detector event and deadline zero test |
| [address, gate, forced and reposition](../../../Rule30/CompassGrowthCounterBeaconPulse.lean) | The actual gate cell, its raw arrival and its edited continuation |
| [equivalent and built](../../../Rule30/CompassGrowthCounterBeaconClock.lean) | Ordinary gated halt equivalence and a concrete edited crop stream |
| [reach and switch](../../../Rule30/CompassGrowthCounterBeaconClock.lean) | Forced local bit, all future program states and exact gated halt times |
