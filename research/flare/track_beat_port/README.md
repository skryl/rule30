# A stationary receiver for timed eight-rule phase samples

A Rule 30 station ignores two copies of `0111101`, then catches an
identical third copy and breaks a clock at site 2. The three dates
agree exactly with the phase stream from one two-counter zero-branch
test compiled to [eight cyclic tag rules](../../double_relay_bobbin_track/overview/README.md).
Lean checks the ordinary orbit from its initial row.

The [general theorem](../../../Rule30/FlareTrackBeatReceiver.lean) is conditional.
It covers every compiled program and input **if the orbit supplies
the timed packets**. The patch for the worked example was found by
matching a known schedule. We have no general construction generating
the packets from an unknown execution on the same orbit.

## One alternating bit

At the start of each [compressed sweep](../track_beat/README.md), take
the phase half p. Set the delay parameter h to the bit length of
`3 × 312 × (number of labels) + 2`. Start at tick 4 with a bit b = 0.

* For p = 0, wait 5 ticks if b agrees with the parity of h and
  11 ticks otherwise. Toggle b.
* For p = 1, wait `11 − (5 × (floor(h/2) + 2) mod 11)` ticks, emit
  `0111101` and reset b to zero.

Every high gets the same treatment. The [encoder](../../../Rule30/FlareTrackBeatClock.lean)
uses no halt flag, gap comparison or counter value. A live pass has
h + 3 or h + 4 lows before the high. Either choice gives exactly
`floor(h/2) + 2` short waits. The packet therefore reaches phase 4
modulo 11. A halt pass has h + 1 lows and one fewer short wait. Its
packet reaches phase 10. [Timed](../../../Rule30/FlareTrackBeatTimed.lean)
proves the two-counter and cyclic tag equivalences with no time limit.
Obtaining p once per sweep and realizing these delays remain physical
tasks. A sweep can take arbitrarily many ordinary Rule 30 ticks.

## What the station does

Let a = 94 + 143m for any natural m. Use the Flare background at
every site strictly to its west. The [port](../../../Rule30/FlareTrackBeatPort.lean)
requires only two clean values per eleven ticks while waiting.
Site a is low at phase 5 and high at phase 10. At all nine other
phases, site a−1 is high and masks its eastern neighbor.

At phase 4, a packet starting at a leaves the western strip unchanged
and forces the correct phase-5 value. At phase 10 its leading `01`
launches a westbound wave for every eastern continuation. A packet
at tick t gives the first missing high at site 2 at t + 183 + 286m.
The spatial `0011` follows one tick later.

The [sender contract](../../../Rule30/FlareTrackBeatChannel.lean) asks for
the same packet at every marked time until release. On all other
ticks only the two clean values apply. No further assumptions are
made after release.

## One autonomous test

Run label 0, which decrements X and loops on a positive value or
jumps to label 1 on zero. Label 1 halts. Start at X = Y = 0.
The [source calculation](../../../Rule30/FlareTrackBeatTrial.lean) gives
h = 11 and three packets.

| Controller pass | Lows before high | Tick | Phase | Physical effect |
| --- | ---: | ---: | ---: | --- |
| Start | 14 | 125 | 4 | Miss |
| Zero check | 15 | 257 | 4 | Miss |
| Halt | 12 | 362 | 10 | Launch |

Start the upper half-line at site a with `0x38fc6`, low bit first,
then zeros. On the [unedited orbit](../../../Rule30/FlareTrackBeatRaw.lean)
those are the **only** packet occurrences at a through tick 362.
For m = 0 the first `00` at site 2 ends at tick 545. Varying m
changes the flight distance while preserving this one computation.

```sh
make orbit_fast
python3 -m research flare_track_beat_port
python3 -m research flare_track_beat_port --shift 2
python3 -m unittest discover -s tests -p test_flare_track_beat_port.py
lake build Rule30.FlareTrackBeatTrial
```
