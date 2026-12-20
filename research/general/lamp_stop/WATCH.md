# A fixed alarm for a variable number of high states

An [Octave](OCTAVE.md) program computes a bit, which becomes the
input of a finite list of unary commands. A command may hold, invert,
clear or set the current bit. If **any updated bit** is high, a fixed
word occurs at absolute sites −519 through 16. If every updated bit is
low, that word never occurs there. The detector starts at tick zero
and needs neither a clock nor memory of the first match.

[Watch.result](../../../Rule30/LampStopOctaveWatchAlarm.lean)
proves this for every finite list and all eight launch states.
[Watch.exterior](../../../Rule30/LampStopOctaveWatchInput.lean)
gives a finite patch between a checkerboard to the west and zeros
to the east. The guarantee for a positive run is the exact first
hit. It permits later hits. The list and capacity for counting high
states are supplied at installation. This is still a finite monitor.

## What travels

Each command produces one actual site on the orbit. That bit sets the
travel time of 91 cycles, all of which preserve it for the next command.
The durations include the command itself.

| Generated bit | Ticks | Distance west | Width in the frame moving right |
|---|---:|---:|---:|
| Low | 849,496 | 279,701 | 1,129,197 |
| High | 843,308 | 285,889 | 1,129,197 |

The faster state moves 6,188 sites farther west. This equals two
ordinary table entries, each consuming 9,260 ticks at a cost of
3,094 sites west. After n commands the table contains 2n high entries
and one final low entry. If k commands were high, the pulse at site zero
comes from zero-based entry 2(n−k). Each extra high saves 6,188 ticks
during travel and 18,520 ticks in the table.

Let P be the total number of Octave ticks, including the final Boolean
projection. If k is positive, the first alarm time is

```text
P + 514 + 1776(P+1) + 868016n + 9260 − 24708k.
```

The installer uses P and n. It does not compute k. A detector checking
for the word at every tick can report the event without decoding the
count. Measuring the time to recover k is an additional external read.

## Why the detector can stay on

The last 17 cells of the detector are the high pattern used by
[the stationary lookup](LOOKUP.md). That test excludes premature
reports. Its first-report proof alone would leave open the possibility
of a spurious high after a low. The new detector checks a contiguous
536-cell pattern. Every valid high arrival supplies the full pattern.
Its first four bits are all zero.

The final low arrival has the latest possible date. A finite inverse
prepared with the known period-34 clock [restores a checkerboard](../../../Rule30/LampStopOctaveWatchCap.lean)
through site −520 at that date. The proof checks that the needed
boundary is present on the ordinary run. The low arrival cannot match
the high suffix. One tick later site −519 is high. At two ticks site
−518 becomes high and remains so forever because the alternating
region now extends through that site. Thus the first two cells of the
word can never match together after a miss. The [exclusion proof](../../../Rule30/LampStopOctaveWatch.lean)
allows any activity farther east.

## Intervening at the generated bit

[Watch.causal](../../../Rule30/LampStopOctaveWatchEdit.lean) covers
a single-cell diagnostic at the result of **any** command. Set that
one site to b before its timing cycles. The earlier count is retained.
The new command contributes b, and the suffix runs from b. The
stationary detector obeys the corresponding retimed first-hit law,
including all-time rejection if this gives a total of zero. No edit
is made on the ordinary orbit.

## Replay

The short replay uses the Octave launch directly, so P is zero.
The native inverse prepares the complete checkerboard cap. The
forward runner follows Rule 30 without border injections.

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.octave_watch 0 N --scan
python -m research.general.lamp_stop.octave_watch 0 N --scan --flip 0
python -m unittest discover -s tests/python/general -p test_lamp_stop_watch.py
```

The AVX-512 replay from zero produced a high at tick 6,032 on site
287,742 after inversion. The full detector matched at tick 854,858.
With just that high flipped, the high suffix never matched through
tick 879,566, and the detector's first two cells passed through
`00`, `10`, `01` starting then. The infinite rejection statement
comes from Lean. The finite scan checks the high suffix every tick
and samples the entire detector on the predicted arrival.

For two commands, `0 NH --scan` produced highs at ticks 6,032 and
849,340 and the alarm at 1,698,166. With `--flip 0` the hold produced
a low at tick 855,528 and the run stayed silent through the cutoff
at 1,747,582. With `--flip 1` the first charge survived and the alarm
moved to 1,722,874. These are AVX-512 checks of the timing law.

The [signed register](METER.md) also loads a variable operand, accepts
negative charges and tests positivity after arbitrary cancellation.
