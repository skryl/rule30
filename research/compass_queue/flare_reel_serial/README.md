# Reel Serial · one write per generated pair

Start the [Reel](../flare_reel/README.md) layout with n copies of 10. The cyclic tag rules (00, 01) turn the input into n new 00 pairs. **After every original letter has been consumed**, a controller can independently set the second bit of each generated pair as it reaches the head. These are n different opportunities on the same run, separated by 143 ticks.

The writes are external interventions. Rule 30 carries each written bit to its two physical readouts. The ordinary tag rule then consumes it and appends 01 precisely for a one. The site-2 alarm receives no external control.

## Serial protocol

Use any positive n. The initial row is identical for all 2ⁿ control strings of length n. For each zero-based index i, let

* t = 143(n+i)
* x = 128+286(2n+1)i+t
* j = 2(n+i)

| Tick | What happens |
| --- | --- |
| t | The natural output at x is zero. Leave it for a zero or flip that one cell for a one. |
| t+11 | The bit at x+11 is the complement of the written bit. Command j has tape 00 or 01 followed by exactly the same tail. |
| t+22 | The bit at x+22 is the written value. It is now the head at command j+1. A one writes 01, a zero writes nothing. |

The two scheduled observations use the original Reel observer. It knows the width and command count, and receives no control string. It remembers the number of surviving pairs after the finite passes.

## A run with two writes

Use controls 101. The initial word is 101010.

| Tick | Action or read | Tape |
| --- | --- | --- |
| 429 | Set site 557 | |
| 440 | Command 6 | 010000 |
| 451 | Command 7 reads one | 10000 |
| 572 | No edit | |
| 583 | Command 8 | 000001 |
| 594 | Command 9 reads zero | 00001 |
| 715 | Set site 4847 | |
| 726 | Command 10 | 0101 |
| 737 | Command 11 reads one | 101 |
| 12062 | Command 12 | 0101 |

Two pairs keep circulating. With controls 100, only one pair circulates. The site-2 traces on those two runs are identical forever. With controls 000, site 2 first reports 00 at tick 12062, the exact first empty command.

## What the proofs cover

* [Control and timing](../../../Rule30/CompassQueueFlareReelSerialResult.lean) identify the single possible edit at each opportunity, ordinary Rule 30 at all other ticks, both raw readouts and all unedited tag steps.
* [Independent rays](../../../Rule30/CompassQueueFlareReelSerialRay.lean) and [the observer](../../../Rule30/CompassQueueFlareReelSerialReader.lean) recover the prefix loaded so far. [The queue proof](../../../Rule30/CompassQueueFlareReelSerialQueue.lean) checks that only the second bit of the current pair changes.
* [The shield](../../../Rule30/CompassQueueFlareReelSerialShield.lean) forms at the first one. Every later write is farther east, so [the signal proof](../../../Rule30/CompassQueueFlareReelSerialSignal.lean) gives a permanent quiet clock even as more bits are loaded. If no one arrives, the original eastern pulse reaches the alarm.

Each fixed width has a finite number of write opportunities and a fixed prospective alarm date. Writes only raise zeros to ones. The first one makes the clock permanently insensitive to these later writes, although the later writes still alter the decoded queue. An autonomous controller and a general runtime exhaustion detector remain open.

```sh
make orbit_fast
python -m research compass_queue_flare_reel_serial 101
python -m research compass_queue_flare_reel_serial 000
python -m unittest discover -s tests -p test_compass_queue_flare_reel_serial.py
lake build Rule30.CompassQueueFlareReelSerialResult
```
