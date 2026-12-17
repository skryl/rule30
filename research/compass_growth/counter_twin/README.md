# Opposite comparator outcomes with one physical layout

For any X > Y compare the [sealed three-label machine](../counter_seal/README.md)
on (X,Y) and (Y,X). The new inputs have **equal finite patch length,
right edge at every tick, physical gate locations, arming tick and
detector deadline**. All sites to the left of the moving protected
boundary also agree through arming. At the common deadline the
fixed detector 0011 at −2 through 1 fires for the first input.
It stays silent forever for the second.

Earlier instruction visits may occur at different ticks. For (2,1)
and (1,2) the preceding Y visits differ by two ticks. Both last X
tests occur at 1394695565725221802145542928727641683918859,
on the same physical site. Swapping operands changes the gate
value. It leaves the last Y gate and the detector in place.

## The width clock

Let A = max(X,Y), L = min(X,Y), B = 2^(A+1). Keep the arming
tick U and total reserved depth H of the original seal. Choose

```text
Q = 13 + 103U + H
phase = (Q − B(2L+1)) mod (2B²)
K = Q − phase
station = 8U + 11K²
R(t) = 143K² + Q + t
```

The rightmost one lies at R(t). A bounded square search recovers
K through arming. Its 2-adic valuation is A+1 and the next A+1
bits above the first one give L. This supplies the unordered
pair and hence Q and the elapsed tick. The common layout contains
no bit distinguishing which register was larger.

To recover the original measured width, set d=A−L. For d>0 choose
j equal to the 2-adic valuation of d. The two possible absolute
marker phases differ by exactly d. At every tick their **rightmost
disagreement** is the pivot of depth Dⱼ. Read this one cell and
compare it to the smaller-phase candidate modulo 2^(j+1). The
result selects the actual phase. For equal inputs either candidate
gives the same phase.

That clock probe lies strictly above every test site. Overwriting
only the terminal X decision preserves the measured width, changes
the decoded successor and the second gate, and determines the
all-time detector behavior. The detector requires no reader.
The additional clock probe is used to certify that the same
physical trajectory still carries the stored-table computation.

## Scope and checks

The encoder knows the unordered input pair and schedules the
comparison after the shorter register drains. It still prepares
the lower guard from boundary histories, and the final Y test uses
the zero literal forced by the machine invariant. The observer
uses nonlocal measurements and arithmetic on large integers.
These limits are shared with the original seal.

```sh
lake build Rule30.CompassGrowthCounterTwinBoundary
python3 -m research compass_growth_counter_twin 2 1 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_twin.py'
```

The sparse replay checks the new position and raw pivot on every
visit. It compares the two real upper suffixes, and reuses the
[28-tick diagnostic](../counter_seal/README.md) that remains
unchanged under translation. The original far detector's first-hit
and permanent-silence guarantees come from Lean. The replay uses
the same bounded table of pivot depths through 36.

The namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin`.

| Results | Scope |
|---|---|
| [recover](../../../Rule30/CompassGrowthCounterTwin.lean), [swapped and patch](../../../Rule30/CompassGrowthCounterTwinLayout.lean) | Unordered metadata, equal placement and identical translated cone for each order under the new layout |
| [summary and disagrees](../../../Rule30/CompassGrowthCounterTwinTime.lean), [clock and visits](../../../Rule30/CompassGrowthCounterTwinRead.lean) | Elapsed time, one-pivot phase comparison and stored instruction readout |
| [response, unchanged and branch](../../../Rule30/CompassGrowthCounterTwinControl.lean) | Two physical controls and a clock-preserving one-site alternative |
| [simulation, correct and shared](../../../Rule30/CompassGrowthCounterTwinSim.lean) | Two.Realizes and opposite all-time outcomes at the common deadline |
| [boundary, same_length and shared_lower](../../../Rule30/CompassGrowthCounterTwinBoundary.lean) | Exact rightmost disagreement, equal patch size and protected lower half-line |
