# Erasing a generated flag and reading the survivor

On one Rule 30 orbit a generated one writes **0110**. Its middle bits
return to the same head nine and ten pops later. Each writes another
0110. Change just site +5 on the first write and the emitted word is now
**0010**. The first child disappears, the second still writes, and both
children return on the next round. A fixed detector sees exactly two
missing reports over the entire infinite trace.

A second experiment drops a whole appendant, including its presence bit.
The other child survives. No new commands or inputs are required after
either intervention.

## The changing tape

The original cyclic program is `(10, ε)` with phase 1 marked. Number
the pops and phases from zero. For a nonnegative p the two input words
are 1 followed by 2p or 2p+1 zeros. The first pop consumes 1 and appends
10 behind the remaining zeros. One by one those zeros leave the tape.
After 2p+1 pops the two tapes are 10 and 010. The first reaches the mark
by reading the newly generated 1. The second alternates 010 and 10,
continuing to write ordinary data forever.

The [Siren compiler](../../compass/siren/README.md) encodes bits as `b000` and replaces
the marked write by `0110`. The eight compiled appendants, in order, are

```
10000000   0110   0110   ε   0110   0110   0110   ε
```

[The original tape proof](../../../Rule30/CyclicScanHornRepairOriginal.lean)
matches its entire encoded tape at every four-pop boundary through the
first mark, or forever for the quiet input. The compiled process continues
after that mark. Let A = 8p+4. The first flag is written at compiled pop
A, behind seven remaining zeros. At pop A+8 it returns to the head. Each
of its two high bits consumes one pop and appends a full flag. At the
start of pop A+8+4n the entire live tape consists of n+1 flags. Each
complete pass through an existing train doubles its length.

## Two diagnostics on live outputs

Both diagnostics start with the unmodified positive board. The changed
tape takes the same cyclic-tag step at every pop except the specified
write. At that write the consumed head and phase advance as usual, with
only the appended word changed. [Every individual pop](../../../Rule30/CyclicScanHornRepairPops.lean)
keeps all queued bits, including zeros.

* **Clear one high at A.** Site +5 changes from 1 to 0. The occupied
  four-bit word becomes `0010`. The read at A+9 changes from 1 to 0 and
  its appendant changes from `0110` to ε. The read at A+10 is still 1
  and still writes `0110`. [The one-site theorem](../../../Rule30/CyclicScanHornRepairGeneration.lean)
  proves the intervening four raw head bits equal the damaged word.
* **Drop a whole second child.** Choose any r ≥ 0 and pop A+10+4r.
  Toggle sites +2, +3, +5, +6, +7. The occupation site +3 is now high,
  so the emitted word is ε. The prior child from pop A+9+4r is still
  present. Only this one detector event disappears. The other changed
  sites recover the ordinary positive register by the next read.

[The return proof](../../../Rule30/CyclicScanHornRepairLand.lean) handles an
arbitrary east exterior. Both altered packets use the same three commands
as the ordinary packet. The single-bit change passes through a third
physical register state at the next nine reads. The five-site change
rejoins the positive register immediately after the edited pop. No later
operation reads an external edit schedule.

After either change, for every n > 0 with A+8+4n past the edit, the
compiled tape at that pop is exactly n flags. Its next pass contains
2n flags. [The surviving train](../../../Rule30/CyclicScanHornRepairTrain.lean)
continues growing without bound, and the regenerated bits keep causing
physical writes.

## Fixed observations

Each compiled pop lasts 86,009 ticks. At its start raw site +5 reads
the head. The following observations use fixed offsets within each pop.

| Offset | Observation |
|---:|---|
| 36,861 | Site +3 high means ε. Otherwise read +0, +5, +6, +2 and, when +0 is high, also −7, −6, −5, −4. |
| 36,861 | Sites +4 through +7 contain 0110 exactly when the appendant has adjacent ones. |
| 50,100 | A fixed 4,580-cell horizontal word at −4964 or a 4,096-tick word on column −869 reports each 0110. |

[The alarm theorem](../../../Rule30/CyclicScanHornRepairAlarm.lean) covers every
possible start time, including vertical windows straddling an intervention.
Neither detector takes a pop number, clock or edit bit. [The simulation](../../../Rule30/CyclicScanHornRepairSimulation.lean)
advances 344,036 ticks per original read up to the mark.

## Raw replay

For p = 0 each row below was run for 1,602,358 consecutive sensor
samples with eastern period 01011. The replay checks all column windows,
every physical head, full appendants and spatial words at candidate
launch times.

| Input | Changed pop | Nonempty appendant pops | Detector ticks |
|:---|:---|:---|:---|
| 1 | none | 0, 4, 13, 14, 17, 18 | 394136, 1168217, 1254226, 1512253, 1598262 |
| 1 | 4, one high | 0, 4, 14, 17, 18 | 1254226, 1512253, 1598262 |
| 1 | 14, whole child | 0, 4, 13, 17, 18 | 394136, 1168217, 1512253, 1598262 |
| 10 | none | 0, 8, 16 | none |

The [western instruction stream](../../../Rule30/CyclicScanHornRepairBoard.lean)
depends only on p. After the prefix it repeats every 56 Nine commands.
At fixed p both inputs and all their diagnostic runs share the same
periodic exteriors. The parameter p chooses the delay. The source train
contains identical copies, and the physical register does not separately
store their multiplicity. In particular the late deletion can reduce the
source length without altering subsequent reports. The register supports a live,
editable generated bit on this restricted family. General FIFO storage
remains open.

```sh
make orbit_fast preload_fast
python3 -B -m research cyclic_scan_horn_repair 0 1 --pops 19
python3 -B -m research cyclic_scan_horn_repair 0 1 --pops 19 --edit 4
python3 -B -m research cyclic_scan_horn_repair 0 1 --pops 19 --edit 14
python3 -B -m unittest discover -s tests -p test_cyclic_scan_horn_repair.py
lake build Rule30.CyclicScanHornRepairBoard
```
