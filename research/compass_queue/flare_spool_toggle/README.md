# Spool Toggle · changing a generated bit in flight

[Spool](../flare_spool/README.md) runs the cyclic tag program **(00, 01)** on a restricted input family. Every input symbol is consumed before the final pass over the generated queue. During that pass, a single physical cell can still change the outcome **in either direction**.

This is an intervention test. The experimenter flips one cell after initialization. No autonomous tag instruction has been shown to perform that flip.

## What changes

Start with n copies of 10 and a final pair 10 or 01. Call the last input bit c. After 2n+2 commands, the generated tape is 2n+1 zeros followed by c. Let k = 2n+2. Choose any q from 0 to n.

1. At command j = 2(k−q)−1, the remaining queue is 2q zeros and c. At tick 35+572(k−q), site 10+286q contains the literal bit c.
2. Flip only this site. The decoded tape changes only at its final symbol. All earlier physical rows and earlier decoded states are unchanged.
3. Let Rule 30 run normally. After another 572q ticks, site 10 contains the edited bit and the decoded tape is that singleton. The waiting time can be arbitrarily long.
4. An edited zero empties the tape 15 ticks later. Site 2 reports its first 00 on that exact tick. An edited one rewrites 01 indefinitely and site 2 keeps its eleven-tick rhythm forever.

The same observer reads the two experiments. It needs the original width and a contact count to reconstruct the full tape. Neither the scheduler nor the observer takes the intervention as a parameter. The physical alarm uses only site 2 and its previous value.

## Example

With n = 2 and q = 1, the experiment on 101001 starts out productive. Command 6 has generated 000001. At command 9, tick 2895, the unedited tape would be 001. Flip site 296 from one to zero. The tape now reads 000. At tick 3467 site 10 holds zero, and site 2 loses its high at tick 3482. Starting with 101010 and flipping the same cell instead rescues the queue forever.

## What is verified

* [The control](../../../Rule30/CompassQueueFlareSpoolToggle.lean) and [the shield](../../../Rule30/CompassQueueFlareSpoolToggleLock.lean) establish the later physical profiles. Injecting a zero launches a signal. Cancelling one creates a shield. At station zero the site 9 guard masks the shield's eastern side.
* [Timing](../../../Rule30/CompassQueueFlareSpoolToggleTime.lean) and [the queue proof](../../../Rule30/CompassQueueFlareSpoolToggleRead.lean) cover each contact through exhaustion or indefinitely. Every step except the intervention follows the ordinary tag rule.
* [The result](../../../Rule30/CompassQueueFlareSpoolToggleResult.lean) identifies the generated tape before and after the edit and proves the raw reread at fixed site 10.

The single discriminating bit of the original family already selected its outcome at initialization. This test demonstrates physical sensitivity to later writes. A general tag queue, an autonomous source of those writes and a general halt equivalence remain open.

## Reproduce

```sh
make orbit_fast
python -m research compass_queue_flare_spool_toggle 2 1 1
python -m research compass_queue_flare_spool_toggle 2 0 1
python -m unittest discover -s tests -p test_compass_queue_flare_spool_toggle.py
lake build Rule30.CompassQueueFlareSpoolToggleResult
```
