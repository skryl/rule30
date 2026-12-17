# Hearing a delivered retry in one Rule 30 row

The existing [Stamp detector](../stamp/README.md) is a literal
word of length 149990 at sites −149961 through +28. It recognizes
successful deliveries on [Lamp](../lamp/README.md) **in the
present row**. No history, future samples, clock, or comparison
trajectory is an input to the detector.

For the local tag board, check every tick from zero. The exact times
are

```
5540281 + 2709795*k
```

where the initial tag tape eventually empties, the opening high
survives and the four received bits of retry k are exactly `0110`.
This is 2109 ticks before the column word starts. A one-site loss
removes exactly the affected match. The first new match after that
loss occurs 3895641 ticks after the edit, followed by a period of
2709795 ticks. On initial `011`, arbitrary pin edits cannot forge a
match. Cutting the last append at site 168 and tick 103892 activates
the entire train.

The [direct broadcast](../../../Rule30/TagRelayApexImprintBeam.lean) translates
the word by D and shifts every date by D. All ticks through the last
promised date are covered with one common input encoding.
The [inverse receiver](../../../Rule30/TagRelayApexImprintStation.lean) uses
the original unshifted word and shifts the dates by D. Its guarantee
has no end time. The [Wire](../wire/README.md) preparation can
depend on the input and lead.

## Why later edits cannot defeat the proof

For a candidate row, keep every replacement through the observation
tick. Cancel only later replacements in the proof. The candidate row
is unchanged, and its subsequent ordinary Rule 30 cone forces the
complete dense column word. By the column theorem this is a legitimate
acknowledgment date. At that date, the phase can be recovered from
the row itself, and the entire test window precedes the next pin
intervention. Conversely each successful acknowledgment has phase 5
and exactly the required western suffix. The remote proof also
covers the blank approach, the activation edit and the return seam.

Build `lake build Rule30.TagRelayApexImprintStation`. In namespace
`Rule30.TagRelay.Apex.Pin.Lamp.Imprint`, the main results are
`history`, `exact`, `auth`, `all_ticks`, `switches`, `restored`,
`Broadcast.physical`, `Broadcast.switches`, `Broadcast.recovered`,
`Station.all_ticks`, `Station.recurring` and `Station.recovered`.
The [numerical Lamp replay](../lamp/tag_relay_apex_lamp.py) checks the column
certificate. The equivalence to the single-row test is proved in Lean.
