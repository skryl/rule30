# One moving test for any four-state acceptance table

Let the two live bits be A and B. Each step j takes the next literal
input bit, applies either of two arbitrary four-state maps, and passes
both resulting bits to the next step. Supply a four-bit mask per step,
with bit 2A+B specifying whether the current state should be reported.
The maps and masks may change at every step.

The [all-tick equivalence](../../../Rule30/DrumEastLampFilter.lean) uses the
single path x(t) = −12 − floor(6t/13). At time 101627 + 94380j the
detector fires exactly when the mask accepts the state before step j.
Every other tick is silent. The test itself takes no clock, input,
mask or state argument. These are four-state computations with
preinstalled controls. This does not give a universal halt detector.

## What to read

Let z(i) denote the current cell at x(t)+i. Pack z(−38) through z(6)
into an integer, westernmost bit first. In total the test uses 49 sites.

| Packed value | Report when |
| ---: | --- |
| 9938641800340 | z(86) is low and either z(46) is high or z(76) is low |
| 23943106602816 | z(76) is low or z(81) is high |
| 5846753954726 | Always |
| All others | Never |

The [compiler](../../../Rule30/DrumEastLampFilterCode.lean) sorts the accepted
states first by a reversible permutation. The population of the mask
selects a header. The following [Double](../east_lamp_double/README.md)
update undoes that header and the permutation, applies the selected
map, then installs the next ordering. The raw input is at site
−161026 − 137940j. Calibration of the surrounding tape may use it too.

[State](../../../Rule30/DrumEastLampFilterState.lean) relates successive physical
readings and gives a post-update test by delaying the masks one step.
[Feedback](../../../Rule30/DrumEastLampFilterFeedback.lean) proves a causal
check for singleton masks. Replacing the second write bit 5375 ticks
before the report changes the test to accept exactly when the first
sorted bit and that replacement are both low.

[Finite](../../../Rule30/DrumEastLampFilterFinite.lean) gives all-time detection
for n steps on a periodic west and blank east. Blanking everything
outside [−148581−137940n, 697] preserves the result through tick
101627 + 94380n.

## Replay

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp_filter 10 4e --a 0 --b 1
python -m unittest tests.python.drum.test_drum_east_lamp_filter
lake build Rule30.DrumEastLampFilterFeedback
```

The example fires only at tick 196007. The raw replay checks every tick
through the extra silent step.
