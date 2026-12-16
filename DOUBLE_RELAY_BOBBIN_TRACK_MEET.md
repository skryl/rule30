# An appended digit meets the eastern clock before dispatch

Start with the cyclic rules `000001` and the empty word, on input
`1`. The first command writes six digits. Their last digit reaches
the actual [Quiet](DOUBLE_RELAY_BOBBIN_TRACK_QUIET.md) head on command
six. Keeping the original phase convention for the eastern clock,
add one warmup tick to the physical experiment.

| Tick | Physical site(s) | Actual observation |
|---|---|---|
| 380 | 17024 | Generated head is high |
| 380 | 17025–17039 | Blank gap |
| 380 | 17040–17041 | Approaching clock pair 11 |
| 388 | 17032 | Collision produces zero |
| 390 | 17032 | Zero launches the westbound signal |
| 58354–58358 | 73 | First 00000 |
| 58599, 58600, 58610 | 0 | Three highs |

All are from one ordinary Rule 30 trajectory. A separate diagnostic
flips the head at (380, 17024). This leaves the background at site 73
intact forever. A second diagnostic starts afresh and flips just the
approaching cell at (386, 17034), six ticks after the head appeared.
This too prevents every hit. Changing the new bit at (388, 17032)
instead has the exact same future as changing the command. Finally,
flipping both (382, 17026) and (386, 17034) restores the original alert.

## Physical construction

Choose a Quiet rank k ≥ 1 and arbitrary retry counts. The command
date from the usual external reader is odd. One tick of warmup gives
an even opening t. Put `d = −1 − tap(k+1)`, the actual distance from
the head to the first high of the eastern pair. The sender takes
`h = 2 floor(d/4) + 2` more ticks to launch. Let `T=t+h`,
`J=Solo.Gate.port T n` and `A=J−h`. The displacement index n is free.

The strict west is prepared from just two boundary rays at times
0 through t−1. Its target at t is the [Spare](DOUBLE_RELAY_BOBBIN_TRACK_SPARE.md)
waiting plate with its dummy high at A. The opening supplies a suffix
beginning with the actual command at A+2, or A+1 when d is 3 modulo 4.
The gap and the eastern pair are present on the source itself.
The installer does not append a delayed command or a horizon marker.

| d modulo 4 | Opening suffix from A | Five zeros at 73 iff |
|---|---|---|
| 0 | 10b followed by the gap and pair | b = 1 |
| 1 | 10b followed by the gap and pair | b = 0 |
| 2 | 10b followed by the gap and pair | b = 0 |
| 3 | 1b followed by the gap and pair | b = 0 |

Here b denotes the physical head. To request either logical polarity,
the installer can complement one cell of the initial aperture. Rightmost
disagreement then propagates on precisely this ray. All earlier command
rays and every cell farther east remain intact. The worked example has
d = 16 and requires **no** such calibration. Its incoming suffix agrees
with the original Quiet trajectory at every tick, up to translation and
the one tick of warmup.

## The intermediate signal

For d divisible by four, monitor the offset-three ray from A at the
opening. It first rises at T−2. On that tick the two inputs have
already formed their XOR at J. Two ticks later the same physical site
still has the generated value. The [Welcome](WATCH_HEAD_CANAL_WELCOME.md)
gate transmits it west. The Lean proof `Pair.merge` equates complete
rows after a single command flip and a later flip of this XOR.
`causal` includes the earlier receiver column. When d is 0 or 1
modulo four, `replay` also accepts arbitrary sequences of in-flight
diagnostic flips on the two approaching rays.

The construction covers all finite inputs, commands k ≥ 1 and retry
counts. Quiet continues with zeros after empty. Selecting a low head
therefore gives no general exhaustion test. The selected opening is
external and [its date can reveal the bit](DOUBLE_RELAY_BOBBIN_TRACK_LEAK.md).
This is one physical collision and dispatch from that opening. It
does not turn arbitrary command arrivals into autonomous requests.

## Checks

```sh
lake build Rule30.DoubleRelayBobbinTrackQuietRelayArrival
make orbit_fast
python double_relay_bobbin_track_meet.py
python -m unittest discover -s tests -p test_double_relay_bobbin_track_meet.py
```

In `Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet`, see `common`,
`restore`, `earlier`, `point`, `unmodified`, `alarm`, `read`, `collision`,
`Pair.merge`, `causal`, `toggles`, `replay`, `finite` and `dispatch`.
The tests include the four gap residues, both requested polarities,
missed opportunities, inversion against a separate full construction,
and sampling the earlier command cells on each generated run.
