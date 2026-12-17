# Reel Full · one physical input cell per source symbol

The cyclic tag program **(00, 01)** has a [Lean simulation certificate](../../../Rule30/CompassQueueFlareReelFullResult.lean) on **every finite binary input**, including odd lengths and the empty word. One ordinary Rule 30 orbit supplies two independent ways to detect exhaustion. There are no edits after initialization.

* Watch site 2 for the first 00 on consecutive ticks.
* Alternatively watch sites 1 through 3 for 000 in one row. This occurs one tick earlier.

Either event occurs exactly when the source will exhaust its tape. Both occur **after** the first empty command. On a productive input site 2 repeats 01111011111 forever. Neither detector uses the calibrated queue observer.

## What the source does

Initially the phase is zero. A command removes the head. A one appends 00 in phase zero or 01 in phase one. A zero appends nothing. Every command switches the phase.

Let n be the input length, r the number of ones, and b the number of ones at odd indices counted from zero.

1. After n commands the first generated tape consists of r pairs. Each original one contributed a zero followed by its phase.
2. After another 2r commands only b pairs remain. Even-length inputs give 01 pairs. Odd-length inputs give 00 pairs.
3. The 00 pairs drain. A nonempty sequence of 01 pairs regenerates indefinitely.

Thus the program runs forever exactly for even-length words with a one at an odd index. [Lean derives this criterion](../../../Rule30/CompassQueueFlareReelFullSource.lean) from the ordinary transitions. Every halting run lasts at most 4n commands.

## A physical bank of generated pairs

Every input symbol has a slot. At each positive contact through command 4n, the observer can see two adjacent cells per slot in one row. Take the slots in source order. **Keep a pair if it starts with zero, and skip it if it starts with one.** What remains is exactly the whole first generated tape.

For input 1101 the four pairs at command 4 are 00, 01, 10, 01. Skip 10 to obtain 000101. The original symbols have all been consumed. On the next pass the tape becomes 0101 and remains productive. The [bank proof](../../../Rule30/CompassQueueFlareReelFullBank.lean) applies to arbitrary lengths and combinations.

For input 11111 the corresponding first tape is 0001000100. The odd length puts the next pass in phase one. Command 15 has the tape 0000 and command 19 has the empty tape.

These slots are sparse and keep presenting the same first-pass bank throughout the finite window. They can be read before the source has finished its writes. The [external observer](../../../Rule30/CompassQueueFlareReelFullRead.lean) uses the width and command count to select the unconsumed suffix and assemble the new output. It reads current data cells during the first pass, then uses the current adjacent pairs. After 4n it remembers the count of surviving pairs from the bank and reads each continuing head directly at site 9.

## Geometry and timing

Let S = 286(2n+1), K = (2n+1)n and D = 50+572K. Use the period-143 [Flare medium](../flare/README.md) B[38+x] on both sides. Put zero at 26+286K. For each zero-based input index i choose the following position.

* Use lane i if n is even and i is odd. Otherwise use lane n+1+i.
* Set Aᵢ = 128 + S times the lane, adding 30 if i is even.
* Put the raw input symbol at Aᵢ. All other cells follow the fixed medium.

The [loader](../../../Rule30/CompassQueueFlareReelFullLayout.lean) uses only length and index for placement. Changing any one input symbol changes just its literal site. A high western slot makes a permanent shield. Without one, the eastern signal reaches the receiver. The [alarms](../../../Rule30/CompassQueueFlareReelFullSignal.lean) first occur at D−1 and D respectively, regardless of the actual command count on a halting run.

Start at command zero on tick zero. For commands 1 through 4n, use ticks 143k+126 and 143k+132 for commands 2k+1 and 2k+2. Site 2 is low at each contact. At tick t, Aᵢ+t holds the original bit. The adjacent pair begins one cell before that position for odd i and two cells before it for even i. The [local calculation](../../../Rule30/CompassQueueFlareReelFullFrame.lean) follows these moving cells through all 143 phases. On productive continuations command j beyond 4n is at D+11j+(j mod 2).

## Scope

This proves an all-input simulation for a particular simple program. The alarm is decided by the shield structure present at initialization. It does not show a general runtime exhaustion mechanism. The support and alarm date grow quadratically with input length. The [earlier Reel experiment](../flare_reel/README.md) tests externally supplied later writes on a different layout. Universality remains open.

```sh
make orbit_fast
python -m research compass_queue_flare_reel_full 1101
python -m research compass_queue_flare_reel_full 11111
python -m unittest discover -s tests -p test_compass_queue_flare_reel_full.py
lake build Rule30.CompassQueueFlareReelFullResult
```
