# Four simultaneous cells hear a released Flare again

Read the bits at **−5, −4, −2, 2** at any tick, calling them A, B, C, D.
Use the same rule at every tick.

| Current D | Report when |
|---|---|
| High | A, B, C have odd parity |
| Low | A is high or C is low |

The rule needs no start phase or stored samples. On any
[armed Flare](../../../Rule30/CompassQueueFlareGate.lean) input, its first report
occurs exactly at the first missed high on site 2. If that first report
is at tick b and observation resumes at any tick u after b, another
report occurs in the inclusive interval

```
[u, u + floor((u − b)/2) + 79].
```

Thus deleting any finite set of readings preserves eventual detection.
A quiet input stays silent forever. The dates b and u only enter the
guarantee. The external test is a fixed Boolean predicate on one row,
equivalently a finite set of spatial words. It uses neither a temporal
window nor a clock. It does not supply a single literal Rule 30 pattern.

## Why it works

Number the nine cells −5 through 3 from the least significant bit.
The four observed bits occupy mask 139. An unbroken clock at any phase
has masked value 8, 10, 128, 131, 137 or 138. At the first missing
high, 137 turns to 9. The three western probes are still unchanged.

For recurrence, allow the two *new* end cells of the nine-bit window
to take arbitrary values and enforce Rule 30 only on the seven interior
cells. Starting from the 192 silent windows, repeatedly remove any word
with no silent predecessor or no silent successor among the survivors.
The successive sizes are

```
192 103 75 65 60 56 52 50 48 47 45 44.
```

After eleven rounds the four western cells of each surviving word
are either frozen at 10 or follow the cycle
14, 3, 4, 7, 0, 8, 13, 4, 14, 3, 4, in packed order. The whole
nine-bit window can still branch. On any interval of silence, remove
eleven boundary ticks at each end. The western pair at −3, −2 agrees
at any two remaining times separated by eleven ticks. The
[Echo bound](../../../Rule30/ForwardLoomEchoGap.lean) forces such an agreement
to fail on a sufficiently long interval after release. This proves
the deadline above.

The [rank certificate](../../../Rule30/DoubleRelayBobbinTrackPostFlashRank.lean)
checks all 512 windows and all 2,048 actual local transitions in Lean.
The pruning algorithm may overestimate what a given exterior can do.
The certificate only needs to cover every genuine transition.
[Timing](../../../Rule30/DoubleRelayBobbinTrackPostFlash.lean),
[local rigidity](../../../Rule30/DoubleRelayBobbinTrackPostFlashRun.lean)
and [recurrence](../../../Rule30/DoubleRelayBobbinTrackPostFlashAlarm.lean)
apply to every armed orbit.

## Physical contacts

[Pin](../../../Rule30/DoubleRelayBobbinTrackPostFlashPin.lean) takes a true
Rule 30 appointment from any input and passes it through an arbitrary
number of inverters. A single-site intervention at the appointment
reverses the late response on every suffix of the subsequent run.

[Three](../../../Rule30/DoubleRelayBobbinTrackPostFlashThree.lean) applies the test
to the [shared Match plate](../../flare/three/README.md). On input `10`, the first
report is exactly at tick **6,313,412**. There are arbitrarily late
reports. Changing the computed singleton at site 3,108,149 on tick
97,120 suppresses all reports from the edit onward. These claims
require no numerical hypothesis. For `01`, the original `LockCheck`
checkpoint from FLARE_THREE still supplies the all-time silence proof,
including after the same edit. The same detector therefore recognizes
termination on this two-input family under that one explicit hypothesis.

The plate and the appointment are prepared once. Later reports
continue to witness that event. They do not deliver independently
chosen new operands. Repeated operation on an unbounded sequence of
source commands remains open.

## Reproduction

```sh
python3 -m research double_relay_bobbin_track_post_flash
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash.py
```

The replay regenerates the rank certificate and checks smaller moving
appointments with and without intervention. The large shared-plate
checkpoint has a separate replay in `flare_three.py`.

## Both interventions with the same receiver

[Bridge](../../../Rule30/DoubleRelayBobbinTrackPostFlashBridge.lean) specializes
the [whole movie](../../../Rule30/DoubleRelayBobbinTrackPostFlashPass.lean)
argument to the [three-appendant source](../../penta/bridge/README.md). Both rows
carry the same western preparation. At tick 2,776, site 233,840 holds
the actual generated singleton. Separate diagnostic runs flip only
this bit. All four runs use the same simultaneous four-cell test
from tick zero and have **unconditional Lean proofs**.

| Input | Contact flip | First report | Reports through 466,577 in replay |
|---|---|---|---|
| 10 | No | 466,065 | 314 |
| 10 | Yes | Silent forever | 0 |
| 01 | No | Silent forever | 0 |
| 01 | Yes | 466,065 | 322 |

Both active runs satisfy the late-start bound. Only the counts in
the final column come from simulation. To replay the complete scan,
build `orbit_fast` and run
`python3 -m research double_relay_bobbin_track_post_flash_bridge --full`.

[Tide](../../../Rule30/DoubleRelayBobbinTrackPostFlashTide.lean) covers any
Tidepool opening and intervention with its recovery conditions.
The [Match instance](../../penta/match_tide/README.md) retains its source-only
`Checks` hypothesis. Under it, active runs begin at tick 32,532,440
and satisfy the same bound from every later starting point. The
intervention trajectory includes the original prefix, the actual flip,
and ordinary Rule 30 evolution thereafter.
