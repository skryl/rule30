# A periodic receiver remembers the input through two writes

Two specializations of [Pulse Gap](../pulse_gap/README.md)
have fixed spatially periodic exteriors. The receiver returns indefinitely.
With an 18-tick period, the first three data gates transfer one input
through two negations. Replacing either generated bit changes the next
gate. Even after both replacements a reader can recover the input and
both replacement values from **three samples at site 2**.

## The physical row

| Primary gap | Western period | Depth of first repeating column | First finite site |
| ---: | ---: | ---: | ---: |
| 18 | 1,962 | 40 | −39 |
| 20 | 155 | 1,500 | −1,499 |

Both rows have site 1 low, site 2 high and an arbitrary finite word
beginning at site 3, followed by zeros. The western material is fixed
independently of this word. The two
[Lean encodings](../../../Rule30/DoubleRelayBobbinTrackPulseLoopEncoding.lean)
work for every finite word. Their control column is low on phases zero
and eight. To regenerate the western period, pack this temporal column
with the earliest bit least significant. The column to the west is its
one-bit cyclic right rotation XOR the OR of the current column and its
neighbor to the east. Start with a virtual zero neighbor.
[Columns](../../../Rule30/DoubleRelayBobbinTrackPulseLoopColumns.lean) and
[Tail](../../../Rule30/DoubleRelayBobbinTrackPulseLoopTail.lean) verify the
recursion and both repetitions in the kernel.

The same one-column marker test works forever. Look at every `110`
at site 2, recording its start t. It is primary iff there was no such
start at t−8. At a primary, the next bit at t+3 is copied from site 3
at t+2. A second `110` at t+8 delays the completion by eight ticks.
The [station](../../../Rule30/DoubleRelayBobbinTrackPulseLoopStation.lean)
proves the exact primary dates and these conditional completions.

## The transfer

For the 18-tick receiver, set sites 1 through 46 to 281350 or 281358
in little-endian order. Only site 4 differs. Denote this bit by a.
For the calculations below all sites from 47 on can be arbitrary.

| Input a | Site 3 on ticks 2, 20, 38 | Site 2 on ticks 3, 21, 39 | Completion dates |
| --- | --- | --- | --- |
| 0 | 0, 1, 0 | 0, 1, 0 | 8, 18, 44 |
| 1 | 1, 0, 1 | 1, 0, 1 | 0, 26, 44 |

For a separate diagnostic replace only site 3 at tick 2 by b and
at tick 20 by c. Just before the replacements, these gates have
generated a and the complement of b respectively. The third gate
generates the complement of c for every combination of a and b.
Setting b=a and c=1−a leaves the entire trajectory unchanged.

The two later decisions retain information about the original input.
At tick 26 the site-2 bit is high iff c is low or a differs from b.
At tick 44 it is high iff c is high or a equals b. These bits determine
whether the second and third visits complete eight ticks late.

To recover all three values from the same column, take b at tick 3 and
c at tick 21. If c is high, use the bit at tick 26 as a mismatch flag.
Otherwise use the complement of the bit at tick 44. The mismatch flag
XOR b is a. This three-read decoder uses the launch date as its origin.
Recognition of primary and completion markers uses no date or phase.

[Seed](../../../Rule30/DoubleRelayBobbinTrackPulseLoopSeed.lean),
[Pins](../../../Rule30/DoubleRelayBobbinTrackPulseLoopPins.lean) and
[Loop](../../../Rule30/DoubleRelayBobbinTrackPulseLoop.lean) check the cones,
interventions and decoder. The namespace is
`Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop`.
Useful results include `cycle`, `literal`, `appointments`, `times`,
`pins`, `recover`, `intact`, `steps` and `examplePair`.

These finite periodic rows have bounded primary gaps. They do not
resolve how to retain the increasing gaps of Pulse Gap with a fixed
periodic western exterior. The three-gate transfer concerns the first
three visits. Subsequent contents still follow the ordinary rule.

```sh
python3 -m research double_relay_bobbin_track_pulse_loop 1
python3 -m research double_relay_bobbin_track_pulse_loop 1 --b 0 --c 0
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_pulse_loop.py
lake build Rule30.DoubleRelayBobbinTrackPulseLoop
```
