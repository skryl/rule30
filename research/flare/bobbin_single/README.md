# Two Bobbin inputs share a physical alarm

The two one-record inputs to [Bobbin's five rules](../../forward_loom_bobbin/fifo/README.md)
use the [same general installation](../bobbin/README.md) as every other
Bobbin tape. At every distance parameter n ≥ 0, **site 2 has two
successive zeros exactly when the source exhausts** on this pair.
[Single.result](../../../Rule30/FlareBobbinSingleResult.lean) proves the statement
on the initial row, with no interventions or outside control.

| Input bit | Source tape | FIFO of one positions | Stationary site 2 |
| --- | --- | --- | --- |
| 0 | X0 = `010000` | (1,[1]) → (1,[3]) → (2,[]) | First `00` ends at tick 1348 + 26n |
| 1 | Y0 = `001000` | (1,[2]) → (1,[2]) → … | Follows the oscillator forever |

Each pair lists the write position and the ordered residues. X0
writes a new one at residue 3, then consumes that one without writing
another. The FIFO states occur after 0, 2 and 9 ordinary tag commands.
Its three trailing zeros run out at command 12. On Y0 each pop replaces
a 2 by another 2. [Single](../../../Rule30/FlareBobbinSingle.lean) proves the
two source outcomes and the matching externally parsed FIFO visits.

The initial row encodes the raw starting FIFO by the ordinary fixed
formula. It never computes the outcome. Only one bit changes between
the two installations, at site 41 + 13n, and it literally equals the
input bit. The fixed detector watches the same site 2 for either input.
It needs no FIFO parser, launch schedule or reference values.

## One uninterrupted run

Here are the physical coordinates for n = 0. Add 13n to all sites
except site 2 and the spatial detector. The lower receiver starts
at site 9. Rule 30 creates an upper receiver at site 22 on tick 29.
On X0 it opens at tick 38. On Y0 a permanent shield forms there
at tick 38, before the first generated FIFO visit. On that input
no packet ever reaches the upper receiver after its creation.

| Tick | X0 event |
| ---: | --- |
| 0 | The input bit occupies moving tap 4 at site 41. |
| 129 | The moving parser sees the generated residue 3. Its low digit bit uses tap 7 at site 164. |
| 265 | The parser sees no remaining ones. The occupancy pair uses taps 7 and 8 at sites 300 and 296. |
| 355, 476, 1081, 1136 | Four copies of the packet complete in phase 7. All miss. |
| 1292 | A fifth copy completes in phase 9. The upper receiver catches it. |
| 1318 | The lower receiver catches the return. |
| 1348 | Site 2 misses its first expected high and completes `00`. |
| 1349 | Sites −2 through 1 first display `0011`. |

A packet is the six cells `111101` at sites 30 through 35.
One tick later its four inner cells read `0000`. That is its
completion. [Single.packets](../../../Rule30/FlareBobbinSinglePacket.lean)
checks every tick from upper receiver startup through this catch,
including ticks between receiver visits. All five copies arrive
after the empty moving visit. The phase change of the last pair
also satisfies the [general retry theorem](../../../Rule30/CompassQueueFlareResendTrainAccept.lean).

## How the moving cells affect the alarm

These two extra experiments each change a single cell on X0 and
then let Rule 30 continue. The table lists all packet completions
through the ordinary catch and the first spatial alarm for n = 0.
Add 26n to the spatial alarm time for more distant installations.

| Intervention | Packet completions through tick 1292 | First spatial alarm |
| --- | --- | ---: |
| None | 355, 476, 1081, 1136, 1292 | 1349 |
| Tick 129, site 164 | 355, 476, 806, 993, 1103, 1158 | 1646 |
| Tick 265, site 300 | 355, 476, 1081, 1136 | 1558 |

[Single.generatedCut and Single.blocked](../../../Rule30/FlareBobbinSingleVeto.lean)
show the first edit rules out every parse with head 3 at tick 129.
Either edit also spoils the empty pair and rules out every empty
parse at tick 265. [Single.terminal](../../../Rule30/FlareBobbinSingleTests.lean)
shows the second edit leaves all four early copies intact and deletes
the successful fifth copy. [Single.delays](../../../Rule30/FlareBobbinSingleResult.lean)
proves both spatial delays, including all earlier unedited ticks.

These changes demonstrate causal sensitivity. Either edited run
eventually rings. Neither is a valid nonhalting control. The actual
nonhalting input is Y0, which shields the receiver early. To extend
the result one must exclude accidental packets and premature shields
for arbitrary FIFO states. The same general installation gives a
false alarm on the nonhalting raw tape `01000`. The two-input result
does not prove a general sender or universality.

## Replay

```sh
python3 -m research flare_bobbin_single
python3 -m research flare_bobbin_single --station 13 --backend python
python3 -m unittest discover -s tests -p 'test_flare_bobbin*.py'
lake build Rule30.FlareBobbinSingleResult
```

The replay samples full Rule 30 cones and also checks the two
receiver pulse times. It reads probes before applying each requested
intervention. The three probe bits are the literal input at tick 0,
the generated head location at tick 129 and the terminal location at
tick 265. On Y0 the latter two are comparison coordinates only.
The forever claims use the Lean proofs.
