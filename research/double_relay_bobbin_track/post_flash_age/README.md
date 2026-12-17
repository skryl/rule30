# Recover the source after missing its entire execution

On the [Retry](../../compass_queue/flare_retry/README.md) program `(ε,1)`, a finite
moving observer can recover both input bits from the late Rule 30
wake. It also distinguishes a change to the unmarked writing head
from a change to its generated child. It works for every station
index n and every starting time.

Wait at sites −5, −4, −2 and 2 for any [Flash](../post_flash/README.md)
high. The observer can miss any finite number of highs. If the wake
is at tick t, start the following loop with phase `p = t mod 13`.

1. At site 2 read two consecutive ticks beginning at t. If both are
   low, write p to the register.
2. Move 13 cells west over this 25-tick interval. Stay at the
   starting site through offset 12 and walk one cell per tick
   thereafter.
3. Replace p by `(p+25) mod 13`. Repeat the same test at the new site.

The phase, a register with 13 labels plus empty, the 25-step cycle
and the first sample suffice. No installation index, source tape,
previous detector history, future commands or full time enter the
observer. An observer rebooting at an unknown date needs the current
clock **residue**. It can also maintain this phase from tick zero
while missing arbitrarily many wakeups.

## Why it works

Let L be the start of the first vertical 00 at site 2. By
[Echo](../../../Rule30/ForwardLoomEcho.lean), at site `2−13m` the first 00
starts at `L+26m`. The walker samples at `t+25m`. Every wake has
t ≥ L+1. Consequently the last write occurs exactly at stop `m=t−L`.
Later samples are all too early and earlier writes can be arbitrary.
At this last write the phase is L mod 13. The output stabilizes even
if the register was corrupt at startup. There is no end marker to
certify which write was last while running.

| Ordinary input or one separate edit | L | Stable value |
|---|---:|---:|
| 00 | none | no wake |
| 10 | 192 + 26n | 10 |
| 11 | 203 + 26n | 8 |
| 01 | 4449 + 26n | 3 |
| 11 with the first site inverted at tick 0 | 4449 + 26n | 3 |
| 01 with writing head inverted at tick 6 | 390 + 26n | 0 |
| 01 with generated head inverted at tick 790 | 4526 + 26n | 2 |

The two later diagnostics start the observation theorem after the
port is rearmed at absolute ticks 11 and 792 respectively. The
underlying trajectory continues uninterrupted after the one edit.
The observer is external, with unbounded travel and bounded state.
The result gives an eventually stable label, not a stationary
decider for silence or a Rule 30 implementation of the observer.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age`.
[Wave.unique](../../../Rule30/DoubleRelayBobbinTrackPostFlashAge.lean) identifies
the last hit. [restart](../../../Rule30/DoubleRelayBobbinTrackPostFlashAgeRead.lean)
bounds the delay after any cut. [literal and causal](../../../Rule30/DoubleRelayBobbinTrackPostFlashAgeRetry.lean)
specialize the result to the physical input and generated signals.
The replay takes finite wake and observation windows. For example,
on 01 at n = 0, a restart at 5000 gives 145 writes through stop 999.
The last one is at stop 551 with value 3.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostFlashAgeRetry
python3 -m research double_relay_bobbin_track_post_flash_age
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash_age.py
```
