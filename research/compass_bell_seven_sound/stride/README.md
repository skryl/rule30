# A moving read head with an unbounded approach and a thirteen-tick loop

Watch **0010 at sites −3 through 0** on every Rule 30 tick. On the
following restricted cyclic tag tapes this fixed test reports exactly
empty-tape halting. The receiver loses a high bit of its period-13
rhythm on that tick.

Use the table **(ε, 11)**. A one on phase 1 appends two ones.
All other commands just consume the head. The inputs are the empty
word and **m pairs**, for any m ≥ 1, with all pairs 10 except for the
last pair 1a.

| Tape | Final original read | First empty | First 0010 |
| --- | ---: | ---: | ---: |
| ε | none | 255 | 259 |
| 10 | 1,904 | 1,932 | 3,613 |
| 11 | 1,904 | never | never |
| 101010 | 5,258 | 5,286 | 10,321 |
| 101011 | 5,258 | never | never |
| m pairs, a = 0 | 227 + 1,677m | 255 + 1,677m | 259 + 3,354m |
| m pairs, a = 1 | 227 + 1,677m | never | never |

The initial wait of 255 ticks is fixed. The passive cursor always
starts at site 0. Given the current cursor position, a finite window
determines each next position and duration. The detector uses neither
the cursor nor any of the dates in the table.

## Preparation and scope

Put the [Canal medium](../../watch_head_canal/overview/README.md) through site
**1,066m + 82**, in phase 11 at that site. Follow it by the sixteen
low-bit-first bits of **0x0ADB**, then blank space. Site 533m + 7
is low. Raise just this cell for a = 1. This is one linear-size
encoding with a fixed periodic western exterior, a fixed blank
eastern exterior and no source execution by the installer.

The distinction matters. On a = 0 the incoming packet is already
in the initial row. On a = 1 the one high pin installs a permanent
lock at station 533m. The final input bit suffices to decide this
restricted language. This construction gives a moving read and
rewrite invariant on that orbit. It does **not** extract a first
packet from the ordinary Queue at some as yet unknown future
exhaustion. It has neither general input words nor a universal
program. The initial alternating run has no appends. All generated
symbols occur on the live branch.

## The same rule at every admission

At cursor b, the second phase is indicated by a high at b−2. A high
at b+6 means head one. A first-phase reading with b+4 low or b+2
high means empty. The next command, when present, uses this table.

| Current phase | Condition | Next site | Ticks |
| --- | --- | --- | ---: |
| 0 | b+7 or b+8 high | b | 11 |
| 0 | both low | b+533 | 1,649 |
| 1 | b+5 low | b | 2 |
| 1 | b+5 high | b | 28 |

An ordinary pair advances the cursor one block east and the packet
one block west in 1,677 ticks. A return at the lock consumes and
regenerates 11 in thirteen ticks. On the other branch the packet
reaches the last read station three ticks after empty. It then takes
1,677 ticks per 533 sites to reach the original receiver. The break
follows one tick later.

A separate spatial read verifies the **entire remaining tape** at
each command. Inspect b, b+533, b+1,066 and so on until a marker.
On phase 0 a marker has the empty indication or either b+7 or b+8
high. On phase 1 a marker has b+5 low or b+11 high. Before it, every
station has the same eleven-bit prefix for the phase. At a positive
distance d in blocks, an incoming packet represents d/2 remaining
pairs of 10. A lock represents d remaining pairs with a final 11.
On phase 1 prepend a zero. At distance zero read the singleton or
pair directly, with b+5 the second symbol of a pair. The spatial
scan is a proof of data preservation. No such search enters the
update rule, the cursor step or the alarm.

## Causal checks

Use separate copies of a row for each change.

* On any nonempty halting tape, **one tick before the final read**
  change just the cell at 533m + 6. The next actual head goes from
  zero to one. The write now regenerates 11 after two ticks and
  repeats indefinitely. The original station never reports, even
  though the approaching packet had already traveled through all
  earlier commands.
* On any lap at the live station, lower the second bit of 11 at
  b+5. The tape becomes 10, then 0 after eleven ticks, then empty
  two ticks later. A singleton edit at b+6 instead gives 0 followed
  two ticks later by empty. The local pair 01 appears after sixteen
  or five ticks respectively.
* For these last two checks move the initial scanner to −533m and
  the final station to 0. Then the very same fixed **0010**
  detector reports seventeen or six ticks after the change. The
  proofs allow a general final station 533n. The latter two edits
  guarantee the alarm locally, with no claim that it propagates to
  a more distant station. The unedited theorem and the first
  control work at the original receiver for all n.

## Verification

```sh
lake build Rule30.CompassBellApertureSevenSoundPortStrideCode
python -m research compass_bell_aperture_seven_sound_stride 101010
python -m research compass_bell_aperture_seven_sound_stride 101010 --mode raise
python -m research compass_bell_aperture_seven_sound_stride 101011 --n 0 --mode pair --laps 100
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_stride.py
```

In `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride`,
[Code](../../../Rule30/CompassBellApertureSevenSoundPortStrideCode.lean)
gives `start`, `result`, `full` and `timed`.
[Step](../../../Rule30/CompassBellApertureSevenSoundPortStrideStep.lean)
defines `sim`, an ordinary `Simulation` against the four-cell detector.
[End](../../../Rule30/CompassBellApertureSevenSoundPortStrideEnd.lean)
proves `prior`, `exhaust` and `loop`.
[Choice](../../../Rule30/CompassBellApertureSevenSoundPortStrideChoice.lean)
and [Edit](../../../Rule30/CompassBellApertureSevenSoundPortStrideEdit.lean)
give the controls. The replay advances raw Rule 30 cones for a
finite interval. Permanent silence and all lap counts are Lean results.
