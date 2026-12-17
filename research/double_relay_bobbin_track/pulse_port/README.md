# A self-timed one-column B75 receiver

Watch site 2 at every ordinary Rule 30 tick. Two overlapping words
recover the visit times and gate values. The western exterior is
periodic. No clock phase, timing list or moving head is supplied
to the reader.

| Word at site 2 | Consequence |
| --- | --- |
| `110` starting at t | Another such word starts exactly 8 or 16 ticks later. |
| `101` starting at s | Site 4 holds the incoming bit at s+3. Site 2 shows its complement at s+5, s+7 and s+8. |

After a `110` at t the bit at t+3 tells whether a data gate is
present. If high, the data marker `101` has just appeared at t+1.
A high data value delays the next `110` until t+16. Otherwise
the next `110` starts at t+8. A one-column reader can predict
the long delay exactly when its bits at t+3 and t+6 are 1 and 0.

The `110` clock repeats indefinitely. After a restart at any tick
its next start is at most 15 ticks away. Both detection rules work
at every tick, including the initial phase, when a data marker may
start at tick zero without any preceding clock sample.

## One generated bit controls the next visit

Use the [B75 Pulse](../../forward_loom/b75_pulse/README.md) western row.
At sites 0, −1, …, −8 write `101010111`, then repeat `0111111`
toward the west. At sites 1 to 93 place the bits of `926851 + 16·a`,
low bit first. Sites beyond 93 are arbitrary. Changing a changes
only site 5.

| Input | First three `101` starts | Data dates at site 4 | Values |
| --- | --- | --- | --- |
| 0 | 0, 24, 64 | 3, 27, 67 | 0, 1, 1 |
| 1 | 0, 16, 32 | 3, 19, 35 | 1, 0, 1 |

These are unedited trajectories. The next two visits use the very
same marker and data site. There are no earlier unreported visits
between the displayed ones.

In a separate diagnostic, replace just site 4 at tick 3 by b. For
both original inputs, b alone determines the second visit. High
gives tick 16 and value zero. Low gives tick 24 and value one. On
input zero, keeping the first gate unchanged and clearing site 4
at tick 27 advances the third marker from tick 64 to tick 40.
[Lean](../../../Rule30/DoubleRelayBobbinTrackPulsePort.lean) checks all eight
combinations of input and replacements at the first two gates. The
second intervention always uses the actual second visit.

## Why the marker survives

At any `101` start the five-bit B75 word at sites 1 to 5 is
either `11000` or `11001`. Three ticks later sites 1 to 3 are
zero, the western field has its original phase-three form, and
site 4 is the input bit from site 5. This is the entire required
gate condition. The eastern continuation from site 5 on is free.

Consequently the bit at site 4 can be changed **after** recognizing
the marker. Either choice returns the complete receiver to readiness
five ticks later. The new `110` starts four or twelve ticks after
the data date, according to the replacement. This causal law applies
to every later data visit on every ready B75 run.

* [Marker](../../../Rule30/DoubleRelayBobbinTrackPulsePortMarker.lean) and
  [Gate](../../../Rule30/DoubleRelayBobbinTrackPulsePortGate.lean) prove
  `every`, `offer`, `read`, `choice` and `gate.reset`.
* [Clock](../../../Rule30/DoubleRelayBobbinTrackPulsePortClock.lean) and
  [Predict](../../../Rule30/DoubleRelayBobbinTrackPulsePortPredict.lean) prove
  `repeats`, `grant`, `predicts` and `controls`.
* [Cone](../../../Rule30/DoubleRelayBobbinTrackPulsePortCone.lean),
  [Arrival](../../../Rule30/DoubleRelayBobbinTrackPulsePortArrival.lean)
  and [Source](../../../Rule30/DoubleRelayBobbinTrackPulsePortSource.lean)
  prove the arbitrary-exterior calculation used by `ordinary`,
  `influence` and `Seed.third`.

All these theorems are checked directly in Lean's kernel. None uses
the [separate finite obstruction](../pulse_cut/README.md).
That calculation limits gaps between data visits because every
literal B75 packet is a `101` marker. The clock here has bounded
intervals. Only the first three data visits of the concrete pair
have specified times and values. A connection to an unbounded-gap
tag source remains open.

```sh
python3 -m research double_relay_bobbin_track_pulse_port 0
python3 -m research double_relay_bobbin_track_pulse_port 1
python3 -m research double_relay_bobbin_track_pulse_port 0 --force 00
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_pulse_port.py
lake build Rule30.DoubleRelayBobbinTrackPulsePort
```
