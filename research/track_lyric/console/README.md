# One reusable 35-bit line for the stationary receiver

The [echo experiment](../echo/README.md) can run on a single
auxiliary line for the life of the observed computation. **No global
erase or visit schedule enters the line.** An origin reset pulse
travels east one cell per tick. Behind that pulse every site behaves
as if the entire line had started clean, even if stale data and
older reset pulses still occupy the sites ahead of it.

Import `Rule30.TrackLyricWestProbeConsoleCM`. All names below lie in
`Rule30.TrackLyric.West.Probe.Sync.Relay.Grid`. For every initial
auxiliary bank, `fixed` and `twin` prove the existence of a positive
report exactly for terminating CM2 computations. They cover both
full eight-phase compilers, every source program and every initial
machine state.

The line is additional hardware with growing spatial extent. Its
input still comes from sites zero and one of an unmodified Rule 30
orbit. The survey that learns the initial tape length, a countdown,
two age registers and the arithmetic converting a live answer to
the next wait are external to Rule 30. This does not establish a
fixed finite halt pattern in that orbit.

## The interior cell

`tick` takes the left, center and right records. The boundary has an
input packet. All other cells implement the same function and ignore
that argument (`outer`). No coordinate, time, checkerboard background
or word length is passed to this function.

| Fields | Bits |
|---|---:|
| Current packet, with presence, final tag and two data bits | 4 |
| Two pilot phases, three return wires | 5 |
| Two clocks with a mirror, two travel directions and a three-color wheel each | 10 |
| Two saved colors | 4 |
| Previous packet, both pilot phases and two mirrors | 8 |
| Two-ticks-old long pilot phase and two mirrors | 3 |
| Reset wave | 1 |
| Total | 35 |

`alphabet.put` is an explicit binary encoding. `width` and `faithful`
prove length and injectivity on all states. The older records require
only eleven bits in total. `exactTick` proves that omitting the
remaining fields preserves the update.

The pilot begins on the short channel at site zero. Crossing a short
link takes two ticks and changes to the long channel. The long link
takes three ticks and restores the short channel. Reading the short
phase is equivalent to testing the older pilot at an even address
(`flight`), entirely locally.

## Reset and repeated use

At a capture cue replace only site zero. Its reset flag propagates
right by one site per tick. On a first hit use a blank center and
blank right neighbor while still taking input from the actual left
neighbor. For one further tick use the true center but a blank right
neighbor. Thereafter take all three neighbors as usual. The clean
reference geometry is blank ahead of a front moving at this speed
(`untouched`). At relative tick t all sites j with j ≤ t therefore
coincide with that reference, regardless of all original stale flags
and data (`clean`, `again`). This gives the exact signal at the origin
on every tick (`light`).

The controller `advance` updates the bank on every physical tick,
including idle time. A countdown first reaches a value of the form
three times a power of two. It resets the origin and admits the next
sample on the following tick. The countdown supplies the last tag,
then stays at zero while the echoes travel. The active port counts
ticks since that tag and saves the current age on each occupied echo.
When completion arrives the two saved colors enable the report. On
a live result the port restarts the countdown using the measured
delay minus the time already spent receiving echoes.

`process` starts this control at the learned survey deadline.
`commanded` proves that the actual control reaches the opening of
every required capture. `genuine` rules out extra reports at any
other time. For a terminal command whose last sample is at T and
whose capture has length D, the sole report is at T + 2(D−1).

## Raw replay

```sh
python -m research track_lyric_console
python -m research track_lyric_console --literal
python -m unittest discover -s tests -p 'test_track_lyric_console.py'
```

The default replay uses reset independence to evaluate the clean
portion of each capture using the faster packed echo calculation.
The literal option stores one integer per Boolean channel with bit
j at site j. It advances all occupied sites every tick. It starts
with 37 sites of randomly chosen old data, including reset flags.

The control uses the one-rule program that appends 1, with input 1.
It continues to rewrite a singleton one. The 49,150 ticks spent
waiting for its first echo leave 205,314 ticks to the next sample
deadline, enough to select the next capture.

| Capture ticks | Completion | Last occupied echo after tag | Colors | Report |
|---|---:|---:|---|---|
| 11,329–35,904 | 85,054 | 36,802 | 0,2 | no |
| 93,761–290,368 | 683,582 | 291,266 | 0,2 | no |

The single-rule zero control from the earlier experiment has a
shorter delay than this protocol requires. Its two independent
captures do not constitute a continuous test. The full compilers
have a much larger proved margin. The universal checks are the Lean
theorems above.
