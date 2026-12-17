# Two generated heads meet in a stationary XNOR

One Rule 30 row carries two independent moving
[Needle](../../penta/needle/README.md) sources and a single periodic
[Loop](../pulse_loop/README.md) receiver.
At tick 74 each source presents its freshly appended singleton.
**Site 2 at tick 1,335 is high exactly when these two cells agree.**
Flipping either singleton alone reverses the result on all four inputs.

## Initial row and source clocks

Use the 18-tick receiver with its fixed 1,962-cell western period.
Beginning at site 1, place the following number in little-endian order,
followed by zeros.

```
66 + (78 − 8a) 2^8 + (78 − 8b) 2^180
```

The only variable initial sites are 12 and 184. They carry the
complements of a and b respectively. The same results hold with
arbitrary material to the right of site 1,342.

Each source uses the same cyclic appendants `1, 0, 10`. For input
bit u the initial queue is u followed by its complement. Only a
consumed one appends. Exactly one of the first two commands writes.
The third reads the entire second generation, the singleton u.
On zero the queue empties. On one the queue and program counter
return to their initial state.

| u | First three moving samples | Command appending u | Write mask tick and value | Next tape |
| --- | --- | --- | --- | --- |
| 0 | 0 at 2, 1 at 18, 0 at 74 | 1 | 50, high | empty |
| 1 | 1 at 2, 0 at 42, 1 at 74 | 0 | 18, low | 10 |

The clock uses the actual Needle walk with input length two.
The sources have bases 9 and 181. Strobe s uses tick t = 2+2s.
The first three moving ranks read base+t+3, base+t+2, base+t.
Each source reads its own masks and earlier heads on this row.
In particular, the generated bit at tick 74 is opposite to the
mask at its earlier write. The two admitted cells are at 83 and 255.
[Source](../../../Rule30/DoubleRelayBobbinTrackPulseDuetSource.lean),
[Walk](../../../Rule30/DoubleRelayBobbinTrackPulseDuetWalk.lean) and
[Board](../../../Rule30/DoubleRelayBobbinTrackPulseDuetBoard.lean) prove
these facts through the third command.

## Reception and independent interventions

For diagnostics only, replace the cells at 83 and 255 by c and d
at tick 74. Leave every other cell alone. Setting c=a, d=b gives
the entire ordinary trajectory. The following statements hold in
all 16 cases.

| Primary start | Site 3 two ticks later | Site 2 three ticks later |
| ---: | --- | --- |
| 882 | complement of c | complement of c |
| 1,332 | c equals d | c equals d |

The receiver identifies primary starts by a vertical `110` at site
2 with no such start eight ticks earlier. They recur every 18 ticks,
including after the interventions. Count from zero to visits 49 and
74, or sample site 2 directly at 885 and 1,335. Complement the first
reading to recover c. XOR the two readings to recover d.

Visit 74 also completes early, at tick 1,332, iff **a and b and
(c equals d)**. Otherwise a second marker starts at 1,340.
In the ordinary run early completion means both queues survive.
This timing result remembers the initial inputs in addition to
the admitted bits. Only the XNOR reading depends exclusively on
the two admitted values.

[Edit](../../../Rule30/DoubleRelayBobbinTrackPulseDuetEdit.lean),
[Field](../../../Rule30/DoubleRelayBobbinTrackPulseDuetField.lean) and
[Duet](../../../Rule30/DoubleRelayBobbinTrackPulseDuet.lean) prove
the interventions, exact light cones, detector and halting
interpretation. See `Duet.causal`, `Duet.recover`, `Duet.timing`
and `Duet.meaning` in `Rule30.DoubleRelay.Bobbin.Track.PulseGap`.

Both sources use a finite moving observation and the stationary
result uses two fixed visits. The receiver keeps running, but the
proof does not route later source commands back to it.

```sh
python3 -m research double_relay_bobbin_track_pulse_duet 1 0
python3 -m research double_relay_bobbin_track_pulse_duet 1 0 --d 1
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_pulse_duet.py
lake build Rule30.DoubleRelayBobbinTrackPulseDuet
```
