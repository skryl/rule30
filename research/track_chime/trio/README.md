# Three high pulses set a repeating physical alarm

[Trio](../../../Rule30/TrackChimeTrioAlarm.lean) recognizes three consecutive
highs at phases **26, 23, 26 modulo 35**. Silence between the highs
can last arbitrarily long. A fixed Rule 30 register at x = 0 carries
the progress. A fixed rolling test on x = −884 detects every alarm,
with no alignment assumption and no false starts at other ticks.

The input is the actual traffic reaching the receiver's exposed cells.
The receiver theorem allows any eastern continuation. **No autonomous
link from the moving Queue has been established.** A source theorem
about correctly timed pulses does not prove that those pulses arrive.
The [eight-phase source theorem](../../track/triplet/README.md) gives the input
contract and derives a conditional two-counter halting result.

## Which contacts matter

A block lasts 2²¹ ordinary ticks. State 0 starts with no matches.
A high at the block phase has the following effect. Lows preserve
the state. The fourth state stays latched forever.

| Phase | From 0 | From 1 | From 2 | From 3 |
| --- | ---: | ---: | ---: | ---: |
| 26 | 1 | 1 | 3 | 3 |
| 23 | 0 | 2 | 0 | 3 |
| All others | 0 | 0 | 0 | 3 |

Only two states can change in any phase. Two [stationary
subslots](../beat/README.md) of 1,048,576 ticks therefore suffice.
The first focuses on state 2. The second focuses on state 0 at
phase 26, and state 1 otherwise. A first-subslot change cannot
put the register into the second focus. At most one sample is
requested per block.

At subslot m's tick **1,048,576 m + 12,572**, a low at **x = 160**
means a sample is requested. On a request read the actual three
cells a,b,c at 162, 163 and 164. A high means `a && (b || c)`.
On a bypass these cells may carry unrelated stock bits. The
[request proof](../../../Rule30/TrackChimePin.lean) reads a physical cell
without a state decoder.

The [control](../../../Rule30/TrackChimeTrioWatch.lean) repeats every 70
subslots. It has an ultimately periodic western exterior. A fixed
phase offset is optional. At offset zero a delay of `(8*δ) % 35`
whole blocks realizes any desired phase correction δ since
8 · 2²¹ ≡ 1 modulo 35.

## What the alarm guarantees

The [379-sample or dense detector](../../../Rule30/TagRelayApexBeaconLongWord.lean)
fires exactly at starts **1,048,576 m + 15,163** when the state at
the start of subslot m is already latched. It repeats once per subslot
forever. It can be recognized after any finite missed prefix.

* `Trio.actualAlarm` concerns one unedited orbit and its own contact values.
* `Trio.alarm` and `Trio.forever` compare with a generic pulse stream,
  assuming agreement when the current state needs a value.
* `Trio.transport` allows a sender to retime pulses while preserving
  order, phases, and the set of arrivals. It supplies no mechanism
  for doing so.

## Reproduce the final decision

```sh
make orbit_fast preload_fast
lake build Rule30.TrackChimeTrioAlarm
python -m research track_chime_trio --east 001
python -m research track_chime_trio --east 000
TRACK_CHIME_TRIO_FULL=1 python -m unittest discover -s tests -p test_track_chime_trio.py
```

These runs **start in state 2** with the phase-26 request of subslot
66. The first two matches are represented by the initial register.
Across the two runs only initial cell 31 differs. At tick 12,572
the port is respectively `01110` or `01010`. The high run returns
the latch at tick 1,048,576. The low run returns state 2. Neither
reports at start 15,163. Only the high run matches the 379 samples
at start 1,063,739. This exercises an actual fresh decision and a
subsequent physical report on the same orbit, with no mid-run edits.
