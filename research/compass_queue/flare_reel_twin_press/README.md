# One write, two possible outcomes

[Reel Twin](../flare_reel_twin/README.md) now accepts an intervention at tick 18 + 22k, for any k. Set site 9 to zero and site 13 to one. The tick and both values are identical for all three circulating inputs. No occupancy test chooses a delay or a different operation.

- On 01 and 10 the source has one pair left. The current generated high becomes zero, the program consumes it without appending a replacement, and site 2 has its first vertical 00 exactly 21 ticks later.
- On 11 the edited high still leaves a pair. Site 2 keeps the clock forever. A second identical operation after 22(m+1) ticks exhausts the remaining pair, with no upper bound on m.

The two-pair branch already has site 13 high. Under one-pair occupancy the auxiliary assignment fixes the launch word at sites 6 through 13 to 162 in little-endian order. Four ticks later a verified Flare wave reaches site 9.

This variant uses a common contact schedule. The first eight readouts end on ticks 2, 4, 5, 8, 9, 12, 14, 15. Then every low contact ends at 17 + 22k and every high one tick later. Two opening times and the corresponding table entries changed to keep these states distinguishable. The decoder still uses only sites 2, 7, 9 and 21 on three rows. Site 13 is outside that decoder.

The writes are external. The 11 branch consumes the first write by removing a real pair. That operation does not model a lost packet. A second external write remains necessary to empty it. There is no autonomous signal from an unbounded tag queue here.

The [Lean proof](../../../Rule30/CompassQueueFlareReelTwinPressResult.lean) covers all waits. The replay adapter translates the two fixed assignments into the runner's flip operations by checking the current physical bit, never a future row. A separate scalar test checks direct assignment against the fast replay.

```sh
python -m research compass_queue_flare_reel_twin_press 10 --k 3
python -m research compass_queue_flare_reel_twin_press 11 --k 3 --presses 2 --m 7
python -m unittest discover -s tests -p test_compass_queue_flare_reel_twin_press.py
```
