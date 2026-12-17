# Two clocks detect unequal input bits

Use the cyclic tag program **(0, 1, 01)** on **a00b1**. It halts
exactly when a and b differ. On the same autonomous Rule 30 orbit
one clock loses a high on the first empty-tape command and another
does so after any requested number of 533-site transmission periods.

**Read 0010 at sites −3 through 0 on every tick.** For a one-cell
observer use the first 00100 over time at site −11. Both tests work
without a date or any access to the source display. At the sender
use the same offsets relative to its own position.

## Installation and verdicts

Let s = 533(n + 1) for any nonnegative n. Put the phase-8
[Canal](../../watch_head_canal/overview/README.md) through s. At s+1 through s+46 install
the following word with its low bit first.

```
0x10be7af8 + (a << 10) + (b << 16)
```

The input symbols are exactly s+11 and s+17. All higher sites are
free. The default replay uses zeros. Put D = 1677(n + 1).

| ab | First empty command | First 0010 at sender | First 0010 at 0 | First vertical 00100 ends at −11 |
| --- | --- | --- | --- | --- |
| 00 | Never | Never | Never | Never |
| 01 | 8 | 30 | 30 + D | 49 + D |
| 10 | 8 | 30 | 30 + D | 49 + D |
| 11 | Never | Never | Never | Never |

On both positive branches the sender's vertical 00100 ends at tick
49. At either clock the beat marker 1001 at offsets −4 through −1
appears every thirteen ticks starting at tick 4. The final cell at
offset 0 stays high on these markers until the first loss, or forever.
The marker is still present on the first loss. Each receiver's
[local queue](../rivet_reef/README.md) empties
nineteen ticks after that loss. The sender's *tag tape* is a
separate display and empties on the loss itself.

## How the program computes inequality

A command deletes the head and appends its phase's word only on a
one. Commands 0 and 3 each write an optional zero. Command 4 writes
a one. The resulting tape contains zero, one or two zeros followed
by a one. Command 5 turns this into 01 on equal inputs and 1 on
unequal inputs. The head of command 6 is now the exclusive or.

| Command | Tick | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 00001 | 00011 | 10001 | 10011 |
| 1 | 1 | 0001 | 0011 | 00010 | 00110 |
| 2 | 2 | 001 | 011 | 0010 | 0110 |
| 3 | 11 | 01 | 11 | 010 | 110 |
| 4 | 12 | 1 | 10 | 10 | 100 |
| 5 | 13 | 1 | 01 | 01 | 001 |
| 6 | 21 | 01 | 1 | 1 | 01 |
| 7 | 26 | 1 | 0 | 0 | 1 |
| 8 | 30 | 1 | Empty | Empty | 1 |
| 9 | 34 | 01 | | | 01 |

The [display](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallyView.lean)
uses single cells for payload and occupancy. Each initial command has
its own layout. At tick 13 the two zero slots use occupancy +24 high
and +29 low, and their payloads are +14 and +15. The final one is
+26. All these offsets are relative to s.

At tick 21 the leading zero at +1 is present precisely when +5 is
low. A final one at +2 is always present. Command 6 deletes the zero
when present, leaving 1. Otherwise it deletes the one and writes 0.
At tick 22 **+6 is the resulting singleton**. It appears again at +4
at tick 26. On the continuing branches the observations from command
7 recur at intervals of thirteen ticks, displaying 1, 1 and 01.
The [alignment proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallyAligned.lean)
checks every command until first emptiness or for all time.

## Which cells decide the verdict?

A [single assignment](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallyControl.lean)
at +5 on tick 21 decides both clocks. Hold +5 low to keep the two
clocks running forever. Set it high to cause both losses. Changing
+5 changes **only +6 on the entire following row**, where the value
is the complement of the assigned bit.

One tick later the written bit at +6 can itself be assigned. Even
if the first assignment disagrees, setting +6 high causes permanent
silence and setting it low triggers both clocks. All other cells of
each edited row stay untouched. The [two-site experiment](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallyEdit.lean)
proves this for all sixteen combinations of the original bits and the
two new assignments. These are separate tests of causation. The four
ordinary orbits use no edits.

In every experiment the assigned bit reaches +4 at tick 26. The
20-bit word starting at +1 is one of four possible patterns.

| Original inputs | +4 high, quiet | +4 low, release |
| --- | --- | --- |
| Equal | 0x092b8 | 0x09010 |
| Unequal | 0x519b8 | 0x51b10 |

The quiet patterns enter a [permanent lock](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallyLock.lean)
by tick 31. Both release patterns join the [ordinary packet crossing](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallyPulse.lean)
at its twenty-ninth transition. The first 01 at s−41 occurs at
tick 158, carrying the same 0x0adb packet on either branch.
Each remaining hop costs 129 ticks.

This result concerns four inputs with a bounded source decision.
The unbounded delay comes from travel. The two optional writes and
the single-bit interventions do not yet implement a sender that can
wait for an arbitrary number of source commands before deciding.

## Reproduce

The [replay](compass_bell_aperture_seven_sound_rivet_tally.py)
steps an exact cone. It reads the source displays and checks them
against a separate tag simulation only after the raw run. Use
`--stages` to print the two 32-stage certificate prefixes.

```sh
python -m research compass_bell_aperture_seven_sound_rivet_tally 01
python -m research compass_bell_aperture_seven_sound_rivet_tally 11 --head 1
python -m research compass_bell_aperture_seven_sound_rivet_tally 01 --head 1 --write 1
python -m research compass_bell_aperture_seven_sound_rivet_tally 10 --n 2 --through 5200
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_rivet_tally.py
lake build Rule30.CompassBellApertureSevenSoundPortRivetTallySignal
```

See [the combined theorems](../../../Rule30/CompassBellApertureSevenSoundPortRivetTallySignal.lean)
in namespace `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Tally`.
