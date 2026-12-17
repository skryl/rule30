# Drift Scan · a missing beat exactly when the generated queue empties

The same two cyclic tag rules as [Drift](../flare_drift/README.md) now work on an unbounded family of tapes. **The first double zero at site 2 ends on exactly the first empty command.** The experiment uses one ordinary Rule 30 orbit with fixed period-143 backgrounds. No external writes or changes occur during a run.

## What the input can do

Use m+1 pairs. The default pair is 01. At most one pair, indexed i from zero, may be 11. Phase zero appends 0 on a one. Phase one appends 01 on a one. Both phases delete the head and append nothing on a zero.

* With no mark the tape circulates forever and writes a fresh 01 every two commands. Site 2 repeats `01111011111` forever.
* With a mark the tape empties on command **L = 5m+6+2i**, counting the initial tape as command zero. Site 2 follows the same clock up to a missing high at **50+572L**. The missing high completes the first 00.

The [encoder](../../../Rule30/CompassQueueFlareDriftScanCode.lean) copies the complement of the leading bit of every pair into a separate slot at `26 + 286(5m+6) + 572i`. The support, periods and all other cells are shared for a given width. No tag step is performed by the encoder. The placement is tuned to this family's known run lengths. Unmarked tapes of different widths share the very same physical row.

## The generated queue

Write A for 01. The initial tape is Aⁱ 11 Aᵐ⁻ⁱ. Each normal pair rotates to the back. The marked pair writes 001. After 2m+2 commands **every original symbol is gone**, leaving Aⁱ 001 Aᵐ⁻ⁱ. After 2i more commands the newly written 001 is at the head. Consuming it writes a zero. The remaining Aᵐ 0 starts at phase one, so each pair turns into one zero. Finally the m+1 zeros drain.

For m = 2, i = 1, the input is 011101.

| Command | Tick | Station | Tape |
| ---: | ---: | ---: | --- |
| 0 | 50 | 18 | 011101 |
| 6 | 3482 | 12 | 0100101 |
| 8 | 4626 | 10 | 0010101 |
| 11 | 6341 | 7 | 01010 |
| 15 | 8629 | 3 | 000 |
| 18 | 10346 | 0 | ε |

## Alarm and reader

The **physical alarm** watches site 2 alone every tick for 00. It needs no width, command count, station index or tape decoder.

The **external queue reader** knows m. The first command is at tick 50 for even m and 49 for odd m. After each command wait 571 ticks on a high at site 2 and 573 on a low. On this schedule site 0 selects the parity of a fixed grid. Scan west to east through q = 0,…,7m+6. High selects even q and low selects odd q. The first selected low pin at `2 + 286q + q%2` gives the station. Two auxiliary pins at offsets 7 and 11 recognize a shield and stop the search. On these autonomous runs they always pass before a signal.

The [readout](../../../Rule30/CompassQueueFlareDriftScanRead.lean) uses only the width and one current row. With no station the tape is the ordinary phase-dependent rotation. With a station the [explicit table](../../../Rule30/CompassQueueFlareDriftScanSource.lean) unpacks q as the residual tape. The packet moves one station west per command until q = 0. The [theorems](../../../Rule30/CompassQueueFlareDriftScanRun.lean) verify the entire tape and phase at every command through exhaustion and forever on the productive inputs.

This is a compressed moving signal. A single exceptional pair determines the whole calculation. The response starts from the initial mark. The proof does not give independent arbitrary queue symbols, a general exhaustion detector or universality.

## Reproduce

```sh
make orbit_fast
python -m research compass_queue_flare_drift_scan 2 --mark 1
python -m research compass_queue_flare_drift_scan 2
python -m unittest discover -s tests -p test_compass_queue_flare_drift_scan.py
lake build Rule30.CompassQueueFlareDriftScanRun
```
