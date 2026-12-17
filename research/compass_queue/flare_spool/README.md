# Spool · the last generated symbol reaches a fixed site

Run the ordinary cyclic tag program **(00, 01)**. After an arbitrarily long sequence of writes, all input symbols and all but one of the generated symbols have disappeared. **Site 10 now contains that final generated bit.** A zero means the next tape is empty. A one writes 01 and keeps the queue productive forever.

Site 2 alone reports the halt. Watch it on every tick for the first 00. On this family the second zero occurs on the exact first empty command. The ordinary Rule 30 run has no interventions.

## The promised inputs

Start with n copies of 10. Finish with either 10 or 01. Each command removes the head and advances the phase. A one appends 00 at phase zero or 01 at phase one. A zero appends nothing.

* Each of the n leading pairs writes 00.
* The terminal pair 10 writes 00. The terminal pair 01 writes 01.
* After 2n+2 commands the tape consists entirely of generated symbols. It contains 2n+1 zeros and a last bit c.
* After the first 2n+1 generated zeros have been consumed, c is the singleton at phase one. For c = 0 the tape empties at command 4n+4. For c = 1 the tape alternates between 01 and 1 forever.

The [source proof](../../../Rule30/CompassQueueFlareSpoolSource.lean) derives both results from the cyclic tag rules alone.

## A single physical input cell

Take the [Flare](../flare/README.md) background B[38+i] on both sides. For k = 2n+2 put the literal last source bit c at **26+286k**. The same two periods of 143 apply for every width. The [encoder](../../../Rule30/CompassQueueFlareSpoolCode.lean) uses just the word length and its last bit. No source evaluation takes place.

A zero initiates a moving signal at initialization. A one leaves the medium unchanged. The signal's travel time is tuned to these run lengths. This limits the result to the specified two inputs at each width. In particular the generated zeros are represented in compressed form, and the quiet row by itself does not specify the width. Universality and an alarm for unrestricted tag programs remain open.

## Timing and raw readout

Start the separate command reader at tick 583. The [timing rule](../../../Rule30/CompassQueueFlareSpoolClock.lean) uses three fixed sites and no source or width.

* On a low at site 2, wait 24 ticks.
* On a high, wait 548 ticks if site 10 is high or site 9 was high 24 ticks earlier. Otherwise wait 15 ticks.
* The first 00 at site 2 ends the run.

The detector needs only site 2, independently of this timing rule. Its quiet rhythm is 01111011111. On a halting input the high at **1194+1144n** is missing.

The [full queue reader](../../../Rule30/CompassQueueFlareSpoolRead.lean) also uses the initial width and the contact count. For command j use pair index p = floor(j/2) and station q = max(2n+1−p, 0). At a low read 21+286q. At a high read 10+286q. The low reading is the complement of c and the high reading is c. These taps carry the discriminating bit throughout the [motion](../../../Rule30/CompassQueueFlareSpoolLane.lean). Earlier commands can be reading a different head. The queue reader reconstructs the intervening runs of known pairs and zeros from the pair index. At the final pair q = 0, the same two fixed sites work for all n.

For n = 2 the two inputs are 101010 and 101001.

| Command | Tick | Site | Tape for c = 0 | Tape for c = 1 |
| ---: | ---: | ---: | --- | --- |
| 0 | 583 | 1451 | 101010 | 101001 |
| 4 | 1727 | 879 | 100000 | 010000 |
| 6 | 2299 | 593 | 000000 | 000001 |
| 10 | 3443 | 21 | 00 | 01 |
| 11 | 3467 | 10 | 0 | 1 |

The halting run empties at tick 3482. The productive run reaches its next 01 at tick 4015.

## Reproduce

```sh
make orbit_fast
python -m research compass_queue_flare_spool 2 0
python -m research compass_queue_flare_spool 2 1
python -m unittest discover -s tests -p test_compass_queue_flare_spool.py
lake build Rule30.CompassQueueFlareSpoolCode
```
