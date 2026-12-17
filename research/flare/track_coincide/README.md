# A rearming AND gate for the three raw command bits

An ordinary Rule 30 orbit can perform the [three-high test](../../double_relay_bobbin_track/three/README.md)
at a stationary gate. Each frame lasts eleven ticks. Seven input triples
leave the gate ready again. The eighth launches a wave that breaks the
clock at site 2. One autonomous patch exhibits every row of this truth
table, including fourteen consecutive resets.

**The missing part is delivery.** For the fixed eight-rule compiler we
can now ask for three individual copies of command bits at the gate.
The gate performs the conjunction. We have two finite examples of this
copying interface. We do not have a construction that supplies the bits
for every input. Arbitrary sequences of input triples are not guaranteed
to be physically realizable.

## Pin locations

Use a = 120 + 143m for any natural m. Put the period-143 Flare pattern
at every site j below a with phase 38 + j. The first sixteen cells at
and above a must belong to a [set of 1,200 prefixes](../../../Rule30/FlareTrackCoincide.lean).
All higher cells are unrestricted. In frame i, let T = 11i.

| Input | Site | Tick | Command to copy on payload slot k |
| --- | ---: | ---: | ---: |
| A | a + 6 | T | 8k + 22 |
| B | a + 6 | T + 1 | 8k + 12 |
| C | a + 2 | T + 5 | 8k + 2 |

All three inputs use unmodified positive bits. If any bit is zero,
[reset](../../../Rule30/FlareTrackCoincideGate.lean) restores the same prefix
condition for the next frame. No outside reset is applied. If all
three are one, a wave is launched at T + 13. In the first such frame,
the first `00` at site 2 ends at T + 248 + 286m. This is the first
missing high of the eleven-tick clock. Spatial `0011` appears one
tick later at sites −2 through 1.

[The mask proof](../../../Rule30/FlareTrackCoincideStep.lean) follows both
possible incoming bits on every tick. A Boolean in the proof records
whether each pin so far was high. The simulated rule uses only the
three neighboring cells. For an independent regeneration of the
prefix set see [prefixes](flare_track_coincide.py).

## Three copies per eight commands

On every compiled halting trajectory, thirty commands before exhaustion
the phase is 2 and the remaining ten-bit tape starts with a high.
Its descendants give two more highs ten and twenty commands later.
Thus testing only j = 8k + 2 retains a guaranteed triple. Any such
triple implies eventual halting by the general spacing theorem.
[Coincidence.sampled](../../../Rule30/FlareTrackCoincideSource.lean) proves
both implications.

The [delivery interface](../../../Rule30/FlareTrackCoincideSparse.lean)
allows spacers between payloads. A spacer needs only A = 0.
Every k must have a slot, and a slot only needs to supply its values
while the station has remained armed. `Coincidence.universalTable`
and `universalClock` then identify the local detector and intact
clock with halting and nonhalting for the single fixed compiler.
These theorems are conditional. The physical spacing, buffering and
ordering of the real Queue commands remain unsolved.

## Three unedited trajectories

Start the given upper word at a, low bit first, with zeros beyond.
Write A + 2B + 4C as one digit per frame.

| Upper word | Frame digits through the first catch | Missing high for m = 0 |
| --- | --- | ---: |
| `0x208d` | `250515634040067` | 402 |
| `0x10eed0d` | `0614040067` | 347 |
| `0x10ee90d` | `0404040067` | 347 |

[The first trajectory](../../../Rule30/FlareTrackCoincideAll.lean) exhibits all
eight inputs. [The other two](../../../Rule30/FlareTrackCoincidePairHigh.lean)
differ at only a + 10. They realize X(00) and X(01) in the same
eight-rule table for **every payload P**. Starting at frame zero, use
five payloads per seven frames with spacers at residues 1 and 5. The
first seven payloads occur in frames 0, 2, 3, 4, 6, 7 and 9.

At command 8 or 9 the second input record writes a different Y record.
Its command 30 is high for X(00) and low for X(01). A at tick 22
changes accordingly. At frame 9 the three inputs copy commands 70,
60 and 50, all high. [Both test inputs](../../../Rule30/FlareTrackCoincidePair.lean)
exhaust after 80 commands without using the variable phase-5 appendant.
The patches were selected to match these finite traces. The single
bit changes a delivered data bit and preserves the final outcome.

```sh
make orbit_fast
python3 -m research flare_track_coincide
python3 -m unittest discover -s tests -p test_flare_track_coincide.py
lake build Rule30.FlareTrackCoincidePairHigh
```
