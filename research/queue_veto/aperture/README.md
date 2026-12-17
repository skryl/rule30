# A live Octet request accepts a bit ten ticks early

At every [Octet](../../track_chime/octet/README.md) request, seven eastern guard
cells suffice to transfer the next bit four sites west onto the
actual five-cell Courier port. In two autonomous runs a single
difference at site 115 determines that bit, the returned branch
and the next stationary alarm. The western clock runs forever on
both inputs.

The examples start **at slot 136 with stage 2 already loaded**.
They do not explain how a running queue would supply the guard and
bit, or how to reach this preparation from slot 0. The full
[Sprint flight](../../track_chime/sprint/README.md) still conflicts with the
western controller. Universality remains open.

## The earlier input

Strings below run west to east. Times are relative to the beginning
of a requested slot, which carries Octet label 5.

| Tick | Sites | Cells | Origin |
| ---: | --- | --- | --- |
| 13,722 | 266–276 | `01010110001` | Forced by the running rail |
| 13,722 | 277–284 | `0111110b` | Required guard and bit |
| 13,732 | 276–280 | `0110b` | Literal Courier contact |
| 14,562 | Register starting at 0 | Label 13 or 3 | Low or high respectively |

[Landing](../../../Rule30/QueueVetoAperture.lean) covers both bits and all
64 assignments to the six remaining cells of the ten-tick cone.
[Active requests](../../../Rule30/QueueVetoApertureRun.lean) proves the sample
for every requested subslot on a normally armed Octet, conditional
on the second line. No requirement is added west of the running rail.
As a separate diagnostic, flipping just site 284 at tick 13,722
preserves the entire western half at contact and reverses the
returned label. Neither autonomous run performs that edit.

## A pair with common backgrounds

At slot 136 use the standard western controller and put the normal
29 cells of label 5 at sites 0–28. At sites 29 and above write
the low bits first of

    584 + b × 2^86

Then continue with zeros. The starts differ only at site 115.
[Arithmetic](../../../Rule30/QueueVetoApertureCone.lean) and
[geometry](../../../Rule30/QueueVetoApertureGeometry.lean) verify that
both inputs really occur. For the same transfer and first two
subslots the eastern continuation beyond site 14,006 can be arbitrary.

Slot 136 samples stage 2 and the high bit advances it to the absorbing
stage 3. The low bit leaves stage 2 in place. On both starts the
stationary detector is silent in the first slot. **Through the end
of the second slot** its sole hit is at tick 1,065,247 on high.
The low run could later accept a new input. On high the detector
continues to report at offset 16,671 in each subsequent non-idle
slot. Both the sparse and dense tests obey these statements.

[Clock](../../../Rule30/QueueVetoApertureClock.lean) proves these claims by
induction and the exact detector theorem. The
[pair](../../../Rule30/QueueVetoApertureResult.lean) has a common ultimately
periodic western background and the same zero eastern background.
On each orbit the western half returns after 73,400,320 ticks and
the active register changes between every two such returns.

## Reproduce

```sh
lake build Rule30.QueueVetoApertureResult
python3 -m unittest discover -s tests -p test_queue_veto_aperture.py
make orbit_fast preload_fast
python3 -m research queue_veto_aperture --full
```

The last command includes native million-tick replays of both
ordinary orbits, sampling the port, the bridge and sparse probes
of both alarm windows. The Lean proof covers all intervening ticks.
