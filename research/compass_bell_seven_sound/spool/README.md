# Repeated writes before an unbounded generated read

**Watch sites −3 through 0 for 0010, every tick.** The four cells
report empty-tape halting for the cyclic table **(10, 10, ε, 10)**
on two families of inputs. Both families make arbitrarily many
writes before the first generated read. A single change at that
read can keep the period-13 clock running forever.

| Input | Appends before the first generated read | First empty | First 0010 |
| --- | ---: | ---: | ---: |
| ε | 0 | 235 | 259 |
| 1010 | 1 | 3,589 | 6,967 |
| 10100 | 1 | never | never |
| 10101010 | 2 | 6,943 | 13,675 |
| 101010100 | 2 | never | never |
| (1010)ʳ | r | 235 + 3,354r | 259 + 6,708r |
| (1010)ʳ0 | r | never | never |

Take r positive in the last two rows. Each actual append is the
same pair **10**. The shorter word empties after exactly 8r
commands and 2r appends. On the longer one, newly generated pairs
continue replacing consumed ones forever.

## An example on the generated data

For r = 2, the first eight commands on both inputs include two
appends. The four emitted bits, read in order from the evolving
Rule 30 row, are **1010**. At tick 3,589 the passive cursor is at
site 1,066 on both orbits. Here are its next commands.

| Tick | Shorter tape | Append | Longer tape | Append |
| ---: | --- | --- | --- | --- |
| 3,589 | 1010 | 10 | 01010 | ε |
| 3,594 | 01010 | ε | 1010 | 10 |
| 3,600 | 1010 | ε | 01010 | ε |
| 3,606 | 010 | ε | 1010 | 10 |

On a separate copy of the shorter run lower **site 1,072 at tick
3,589**. This is the actual head bit. The first append disappears
and the following command writes a pair. From that change onward,
the entire decoded queue and phase follow the longer input. The
alarm never occurs. The first 3,589 ticks on this copy were
identical to the halting run.

The same result holds at the first generated head of every shorter
nonempty input, at site **533r + 6** and tick **235 + 1,677r**.
The full spatial effect of changing the bit there is **inserting
a leading zero** in front of the generated tape. The old first
one remains in the decoded suffix. No write or intervention is
needed in the original simulation.

In fact every one of the 2r appending commands on a halting run
is sensitive. At append j, counting from zero, lower site 533j + 6
at tick 235 + 1,677j. The raw write disappears and the detector
remains silent forever. For j positive this gives the live tape
0(10)ʲ. Only at j = r does this edit preserve the whole prior tape
behind a single extra zero.

## What is physical and what is reconstructed

The local cursor always starts at site zero after a fixed 235 ticks.
At position b read the following literal pins.

* Sites b−1 and b−2, in that order, give the two binary phase bits.
* On phase zero a low at b+7 means empty.
* When nonempty, b+6 is the head. Reading **10** at b+6 and b+5,
  in that order, means emit exactly these two bits. Every other
  pair emits nothing.
* Phases 0, 1 and 2 advance in 5, 6 and 6 ticks at the same site.
  On phase 3 a zero head moves 533 sites east in 1,660 ticks.
  A one stays at the same site for nine ticks.

These instructions describe a passive reading of autonomous Rule 30.
A separate spatial reconstruction verifies the entire queue, including
its unconsumed and generated portions. It measures b/533 from the
fixed origin and looks for the first marker in a row of stations
533 sites apart. A packet approaches by two such intervals per
ordinary four commands. A permanent lock gets one interval nearer
until the cursor meets it. The two distances determine the runs of
alternating symbols. This is **compressed storage**. The position
supplies a count for verifying the whole word. It is unnecessary for
selecting a step, local head, write pair or alarm.

The medium is the same as in [Stride](../stride/README.md).
Put phase 11 through site **2,132r + 82**, then sixteen bits of
0x0ADB low bit first, then zeros. Only the optional extra zero
raises the initially low cell at **533r + 7**. Both initial
preparations include the packet bits. The longer input installs a
lock at 533r from the outset. The input language is regular, and
the presence of the extra zero suffices to predict halting. This
does not provide an arbitrary-data source or extract a packet from
a general Queue computation.

## Reproduction

```sh
lake build Rule30.CompassBellApertureSevenSoundPortSpoolControl
python -m research compass_bell_aperture_seven_sound_spool 10101010
python -m research compass_bell_aperture_seven_sound_spool 101010100
python -m research compass_bell_aperture_seven_sound_spool 10101010 --flip 2
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_sound_spool.py
```

The replay evolves finite cones and compares phase, full tape and
written bits with an independent cyclic tag interpreter in the tests.
Only Lean proves the conclusions for arbitrary lengths and all
future times. In `Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool`,
[Step](../../../Rule30/CompassBellApertureSevenSoundPortSpoolStep.lean)
gives the simulation, [Load](../../../Rule30/CompassBellApertureSevenSoundPortSpoolLoad.lean)
the fixed encoding and detector, and
[Cursor](../../../Rule30/CompassBellApertureSevenSoundPortSpoolCursor.lean)
the complete moving read.
[Run](../../../Rule30/CompassBellApertureSevenSoundPortSpoolRun.lean)
proves the exact first empty and recurring states.
[Print](../../../Rule30/CompassBellApertureSevenSoundPortSpoolPrint.lean)
ties the generated tape to the history of raw write pairs.
[Control](../../../Rule30/CompassBellApertureSevenSoundPortSpoolControl.lean)
proves the interventions, including `allWrites`, `midpoint` and
`continueAfter`.
