# Pass a generated tag head through any number of literal controls

Watch **0010 at sites −3 through 0** on every Rule 30 tick. It first
appears precisely when the tag program generates its mark **and**
the binary control word has odd parity. At that moment the ordinary
period-13 word 0011 loses its last bit. Exactly 98 ticks later the
fixed word **00 at sites −32, −31** and two consecutive lows at −31
both occur for the first time. Otherwise both stations stay in phase
forever.

The control word can be arbitrarily long. Each letter reaches a
different cell at its own time. Changing one letter reverses the
outcome whenever the generated mark is present. There is a single
initial row and no intervention during the ordinary run.

## Geometry

Use a source symbol b followed by a nonempty control word of length
n + 1. The [original Sound program](../overview/README.md)
has two cyclic appendants, 1 and 0, and starts at phase 0 on b.
A one writes a new one which becomes the phase-1 marked head. A zero
drains. The physical input has period 533 to the west through site
zero. Its variable strip starts at 1 and spans 13281 + 8085n cells.
The eastern tail is blank.

| Event | Tick | Site |
| --- | ---: | ---: |
| Moving Queue head contact | 196 | 13462 + 8085n |
| Letter j, starting at zero | 274 + 195j | 13418 + 8085n − 90j |
| Gate output | 319 + 195n | 13399 + 7995n |
| First period error if enabled | 42431 + 25350n | 0 |
| First double low if enabled | 42529 + 25350n | −31 |

These times follow from the evolution. Both detectors can run from
tick zero without knowing the word, its length or any of the times.

The eastern source uses the same Queue calibration as Sound with a
common advance of eight ticks in the moving frame. After 49 four-tick
strobes the new marked head on the positive run has a **high** tap.
This is the rightmost difference between moving rows 49 and 33.
The high bit supplies the eighth cell of a register. The first seven
cells are fixed. The two resulting register states are 3 and 4.

The controller starts with two zero commands, then reads the literal
control word with four zero commands between adjacent letters. Each
command takes 39 Rule 30 ticks. After the two initial commands the
absent-mark path is in state 4. A letter and four zeros keep that
path fixed. On the marked path, states 0 and 1 denote even parity
and states 2 and 3 denote odd parity. Each one interchanges the two
classes. The final letter goes directly to the six-tick release
from [Census](../census/README.md). This produces the
gate output without supplying the parity during preparation.

## Single-cell tests

In a separate run flip just the contact cell at tick 196. On the
positive input this erases the mark from the moving parser. With any
odd control word the oscillator then remains in phase forever. The
same result follows from flipping its western neighbor one tick
earlier. At tick 196 the **entire row** in the earlier experiment
equals the row with the contact flipped, including its eastern tail.

At the launch of any chosen letter, the entire row for the alternate
control word differs at exactly the indicated site. This holds for
each index independently of the preceding letters. Thus a one-cell
flip after the Queue event can either permit or suppress the break
for the very same marked source.

Run the complete finite cone, including both stations, with

```sh
python -m research compass_bell_aperture_seven_sound_relay 1 1101
python -m research compass_bell_aperture_seven_sound_relay 1 1101 --edit -2
python -m research compass_bell_aperture_seven_sound_relay 1 1101 --edit -1
python -m research compass_bell_aperture_seven_sound_relay 1 1101 --edit 2
```

The first case breaks at 118481 and gives the double low at 118579.
The other three remain quiet. The replay checks each observation
through tick 118579. Lean proves the infinite silent cases.

Import `Rule30.CompassBellApertureSevenSoundRelayEarly`. In
`Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold`,
`generation`, `outcome` and `main` give the source, alarm equivalences
and first-error timing. See `sees`, `one`, `launch` and `toggled`
for every letter, `experiment` for the parsed contact and `first`
and `continued` for the earlier edit. The more general
`RelayGate.Mark.report` permits any finite Boolean formula after
this source event.

This construction has a fixed one-symbol tag source. The unbounded
part is the separate stream of controls installed in the same row.
It does not monitor an arbitrary sequence of future tag events or
prove a universal halting reduction.
