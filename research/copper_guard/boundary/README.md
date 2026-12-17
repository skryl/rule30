# A clock contact between generated writes

[Physical family](../../../Rule30/CopperGuardBoundaryPhysical.lean) ·
[Exact detector](../../../Rule30/CopperGuardBoundaryResult.lean) ·
[Quiet controls](../../../Rule30/CopperGuardBoundaryQuiet.lean) ·
[Receiver](../pier/README.md)

Use the same fixed eight-appendant Track interpreter, the same
four-label two-counter comparison program and the same stationary
heartbeat receiver as Pier. Change the initial displacement of the
finite input patch. The selected write is now deep inside the generated
queue and belongs to that generation exactly on the halting branch.

For any n, take Y = 16n and X = Y+1. One ordinary Rule 30 orbit has
all of the following properties.

1. The original tape is consumed. The next generation makes at least
   n real writes before the selected write and at least n more after it.
   Each appends an eight-bit record to a third generation. Each writing
   head is witnessed by an actual calibrated cell.
2. The selected head invokes phase 2 and appends `10000000`.
3. The entire second generation finishes before the first stationary
   alarm. Even the earliest row supporting the finite alarm stencil
   follows or coincides with the third generation boundary.
4. Flipping one cell at the selected launch in a **separate diagnostic
   run** excludes all parses with the original head. Every earlier
   station reading stays unchanged. The decisive reading reverses,
   suppressing the first alarm. Later alarms are possible.

For **every X ≤ Y**, the receiver stays silent on every tick and the
tape eventually exceeds every finite bound. On this branch even a
one-cell edit at any genuine head launch cannot produce a subsequent
alarm. The simulations are always unedited.

## Which generated write?

Let w be the binary letter string underlying the initial Track tape
and let L = 8|w|. The first generation writes 12 cells per letter.
The [second generation](../../../Rule30/CopperGuardBoundarySweep.lean) processes
these records in order and appends one eight-cell record for each
even index. The reader at zero has no access to these boundaries.

The equality reference is the initial letter string for (Y,Y).
Its initial controller has C cells, each encoded by a block of U
letters followed at the end of the array by a slightly longer
terminator. Set q = (C+2)U. Equivalently, q is the reference's
letter count plus 3518437338906624. The address depends only on Y.

* If X ≤ Y, [q is outside](../../../Rule30/CopperGuardBoundarySlot.lean)
  the entire first generated string, counting in records.
* If X > Y, the interpreter has at least four times as many cells.
  Record q exists and its source letter is a block's initial zero.
  Its generated high at j = L+12q+2 writes in phase 2. There are at
  least q/2 writing records on each side.

The predicate concerns this second generation. A nonhalting input may
still reach the same numerical command index in a later generation.

## Physical installation

Let A and R be the initial Queue ages for (X,Y) and (Y,Y) respectively
and S the master stride. The two [displacements](../../../Rule30/CopperGuardBoundaryGeometry.lean)
use the same scale.

```
scale = S · 2^L · 4096^q · 8
station = scale · 2A³ − scale · (2R³ + 1)
```

The encoder uses the two initial representations. It receives no
execution horizon, advance trace, outcome bit or halt date. The single
fixed detector tests every window. It asks for a high in the first
eleven readings and a disagreement between the final reading and the
one eleven ticks earlier. Its window depends only on the fixed table.

On a positive comparison the displacement is an odd multiple of
S·2^(j+1). This puts the rightmost heartbeat discrepancy exactly on the
chosen head ray. The cubic spacing leaves time for all the following
writes, as shown by the [generation bound](../../../Rule30/CopperGuardBoundaryFollowing.lean).
The first alarm at zero occurs when this ray reaches the station.

## Scope

The two initial lengths already determine whether the selected record
exists. This is a restricted comparison family. Placement encodes a
specific record address by arithmetic on the input, and the alarm may
precede full queue exhaustion. A general halting proof still needs a
way to recognize an unknown future terminal event independently of the
initial geometry.

Build the ten modules with `lake build Rule30.CopperGuardBoundaryQuiet`.
