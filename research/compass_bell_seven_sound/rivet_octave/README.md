# Every generated bit can change the first missing beat

Choose any finite binary word `w`, including the empty word. A
single Rule 30 orbit displays a run of a fixed cyclic tag system.
Every data bit in its first generated tape has a physical control
site. Flipping any one at the moment of its command reverses the
eventual alarm. Flipping the last generated singleton also reverses
it. These are separate experiments. The ordinary run has no edits.

**Watch sites −3 through 0 on every tick for 0010**. This first
appears on the first displayed empty tape, as the first missing
high of the 13-tick clock. One can instead watch for **00100 at
site −11 over time**. Its first occurrence ends nineteen ticks
later, on the empty tape of the local receiver. On an immortal
source run neither alarm ever occurs.

[Octave.solve](../../../Rule30/CompassBellApertureSevenSoundPortRivetOctaveSignal.lean)
proves both equivalences. The [causal tests](../../../Rule30/CompassBellApertureSevenSoundPortRivetOctaveResult.lean)
are `flipDatum` and `flipSingleton`. The data are read at unboundedly
many command times across the family, with no bound on the time
of the final causal input.

## Source program

In phase order the appendants are

```
0000    1    1    00000001    10000000    00000000    0    00000001
```

Start in phase zero. The input consists of one `0000 d !d 00`
block per bit `d` of `w`, followed by `00000010 01000000`.
Here `!d` denotes the complementary bit. Write `m` for the
length of `w` and `H` for its number of ones. The following
are consequences of the ordinary cyclic tag transition.

| Commands completed | Remaining tape |
|---|---|
| A = 8m + 16 | One `d0000000` block per bit, followed by `01` |
| B = 16m + 18 | 4H zeros and one sentinel high |
| Q = B + 4H | The sentinel alone |
| Q + 1 | One bit, low for odd H and high for even H |
| Q + 2 | Empty for odd H, otherwise `00000001` |

On a generated high in phase zero, four zeros are appended. The
sentinel therefore reaches phase 2 for even H and phase 6 for
odd H. These write 1 and 0 respectively. At the very next command
**both possible phases have the same appendant**. The singleton
alone decides emptiness. In either phase, a singleton one emits
seven zeros and a one, which regenerates every eight commands.
The [drain proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetOctaveDrain.lean)
covers both continuations.

## Physical computation

A [Rail](../rivet_rail/README.md) register starts
high. The prepared instructions are `m+2` holds, one `(d,0)` per
bit in order, `m+1` holds, then a final inversion. There are
`3m+4` instructions in total. At tick **A + 8i** the head of
the displayed generated block is the actual control of the ith
data instruction. One tick later the same site gives the inverted
occupancy flag. Exactly when occupied, four nearby zeros are the
displayed append. Eight ticks after the command the next register
holds the complement of prefix parity. The actual gates and writes
are proved in [OctaveLive](../../../Rule30/CompassBellApertureSevenSoundPortRivetOctaveLive.lean).

At **T = 24m + 24**, the last instruction consumes the physical
singleton. At T−1 a neighboring high is the preceding sentinel.
The singleton updates the output in one tick and reaches the
[Pin](../rivet_pin/README.md) in eight. A low
singleton sends a packet and a high closes a permanent lock.
The resulting fixed local loss is at **F = 10261 + 3120m** on
the halting branch. Both detectors are independent of m, H,
command count and flight time.

## Reading the separate tape display

The first B commands use one raw tick each, starting at zero.
Then come four possible zero positions per input bit. A vacant
position repeats the current source state. The occupied positions
each delete one zero. Every command appears, as shown by
[Octave.complete and transition](../../../Rule30/CompassBellApertureSevenSoundPortRivetOctaveResult.lean).
At T−1 and T read the sentinel and singleton. At F, site zero
supplies the occupancy of the possible regenerated block. On the
continuing branch, eight literal commands from the local medium
are read each thirteen ticks thereafter.

Every display uses one row, with a known length and slot number.
An extra [moving copy](../../../Rule30/CompassBellApertureSevenSoundPortRivetOctaveBank.lean)
of the input supplies long suffixes, earlier writes and the
zero-position occupancy tests. The live generated heads, new
four-zero writes and final singleton use cells of the actual
register circuit. The alarm requires none of the spare copies.
The diagnostic theorems concern the changed singleton and the
alarm. They do not claim that changing a live datum updates the
spare copies.

**Scope.** This solves an encoded family of inputs to one program.
The installer puts the data both in the instruction strip and in
the spare display bank. The register computes the running phase
parity when the generated blocks are read. It does not wait for
the zero positions to refresh that parity. The instruction count
and the final submission time depend on the input length. This
construction does not autonomously select an unknown exhaustion
time for an arbitrary cyclic tag program.

## Replay

```sh
python -m research compass_bell_aperture_seven_sound_rivet_octave 100 --show
python -m research compass_bell_aperture_seven_sound_rivet_octave 101
python -m research compass_bell_aperture_seven_sound_rivet_octave 101 --edit 2
python -m research compass_bell_aperture_seven_sound_rivet_octave 101 --edit 3
python -m unittest discover -s tests -p '*_rivet_octave.py'
```

For 100 the source first empties at command 72, with alarms at
19621 and 19640. For 101 it runs forever. Each edited experiment
on 101 makes the clock miss its high. Edit 2 flips the last
generated control at tick 56. Edit 3 flips the singleton at 96.
The tests compare every ordinary display in each finite replay
to an independent cyclic tag iterator. The all-time claims are
proved in Lean.
