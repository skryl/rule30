# Can a generated head drive the Chime alarm?

[Chime](../chime/README.md) reads the correct halting predicate for
the comparison family. [Prompt](../prompt/README.md) proves that
the last thirty generated commands on a halting run all contain
stationary alarms. A diagnostic edit separates coincidence from
transmission.

At **any live raw launch**, flip just the physical cell representing
the head, then resume Rule 30. Two things follow.

* The immediate moving row now fails **every** parse with the old head
  bit, at every address and for every remaining word.
* From any restart time the stationary alarm still eventually occurs
  exactly when the **original** comparison would halt. If that comparison
  runs forever, the station stays quiet on every tick.

The second conclusion holds for much wider edits. In the master frame
at any physical tick, replacing the entire half-line east of site 14
arbitrarily leaves this eventual verdict unchanged. The edit starts a
separate diagnostic run. No conclusion assumes that its altered moving
rows continue to encode the original program.

## Geometry and timing

Let `S` be the clock stride, `A` the initial age, `L` the initial
raw tape length and `j` the zero-based dequeue index. Set `D = S·2ʲ`.
Using the protected western pattern one can move a dyadic disagreement
to within one spatial period of the seam. The genuine rank-`j+1` tap
in moving coordinates is at least `−2D−143`. In master coordinates at
launch this puts the true head strictly east of `2D+14`.

For `j ≥ L+3`, the same cell lies east of `D+14` even in the laboratory.
Thus the entire 24-cell station agrees pointwise for the next `D`
ticks after an edit. A halting comparison has a completed alarm inside
this interval, strictly before the next launch and outside the future
light cone of the flipped cell.

The all-time statement uses a different argument. The nine-cell
interface at master sites 6 through 14 is protected at **each** of
eleven phases. That survives every indicated splice. West of the
interface the clock keeps beating. Far to the east, any long enough
silence would reconstruct the periodic western pattern right through
the interface, contradicting its invariant.

This obstruction concerns this wall, threshold and head cell. It
does not rule out a different station or a deliberately penetrable
interface.

## Lean proofs

[Tap bound](../../../Rule30/CopperGuardShadow.lean) ·
[Wall](../../../Rule30/CopperGuardShadowWall.lean) ·
[Repeated fault](../../../Rule30/CopperGuardShadowFault.lean) ·
[Splice](../../../Rule30/CopperGuardShadowSplice.lean) ·
[Single edit](../../../Rule30/CopperGuardShadowPin.lean) ·
[Light cone and comparison](../../../Rule30/CopperGuardShadowCone.lean)

Build with `lake build Rule30.CopperGuardShadowCone`.
