# Reel Latch

A productive [(00,01) Reel Full](../flare_reel_full/README.md) orbit with two surviving pairs can continue on a stationary four-site decoder. The same works after any [Reel Serial](../flare_reel_serial/README.md) loading schedule with two high writes. A first external clear of the generated high at site 9 leaves one pair regenerating forever. A second external clear at the same site leaves the empty tape and breaks the oscillator.

**These are controlled continuations.** The unedited source at this stage regenerates forever. Neither clear happens autonomously. The width, contact number and survivor count are absent from the stationary decoder. Selection of the two-survivor subfamily and calibration of the first low contact still occur externally.

## Read one row

Use the bits at sites 3, 4, 7 and 9 in that order. At a contact a high 4 means empty. Otherwise 3 selects the low phase when high and the high phase when low. Site 7 selects one pair when high and two when low. Site 9 supplies the literal high-phase head. The low head is always zero, also visible at site 8.

| Four sites | Phase | Tape |
| --- | --- | --- |
| 1000 | low | 0101 |
| 0001 | high | 101 |
| 0000 | high after a clear | 001 |
| 1011 | low | 01 |
| 0011 | high | 1 |
| 0010 | high after a clear | 0 |
| any with site 4 high | empty at the final contact | ε |

Only sample at the stated contacts. The four-site decoder has no general meaning between them. Low contacts are 22 ticks apart. Look at site 7 on that same low row. A zero selects the high contact one tick later. A one selects it three ticks later. This local choice is independent of the intervention flags. Compared with Reel Full, this keeps its productive low times and reads a high earlier. Reel Serial enters at its first productive low time and then doubles the pair period.

On a normal high the program consumes a one and appends 01. Clearing it to zero consumes the head and appends nothing. Thus 001 becomes 01 and 0 becomes empty. Every normal pair keeps the count unchanged.

## What the latch stores

Initially this region matches the period-11 background. A clear at clock phase 7 installs a recurring boundary after 21 ticks. The boundary occupies sites 6 through 19. Its invariant allows either eastern input at every tick, so it can wait indefinitely. Sites 6 through 11 have the fixed little-endian word 26 on low contacts and 42 on high contacts. These words supply the one-pair readout even as the rest of the region evolves.

A second clear at phase 9 changes the word 42 to 34. Two ticks later there is an ordinary Flare wave at site 9. The first horizontal 000 at sites 1 through 3 follows 18 ticks after the clear. The first vertical 00 at site 2 completes 19 ticks after the clear, exactly on the first empty low contact. With zero or one clear, the entire site-2 trace stays on the clock forever. The receiver does not count pairs or watch the decoder.

For either starting time S let m be the number of normal two-pair laps before the first clear, and k the number of normal one-pair laps after it. There is no bound on either wait. The control ticks are S + 22m + 1 and S + 22(m+k+1) + 3. The vertical alarm completes at S + 22(m+k+2).

## Replay

```sh
python -m research compass_queue_flare_reel_latch 11 --serial --m 3 --k 5
python -m research compass_queue_flare_reel_latch 0101 --m 1 --k 2 --clears 1
python -m unittest discover -s tests -p test_compass_queue_flare_reel_latch.py
```

In the first example serial loading starts from 1010. The latch enters at tick 5770. The clears occur at 5837 and 5971. The alarms first appear at 5989 and 5990. The second example omits the terminal clear. The command prints a finite window of the quiet branch.

The runner samples before same-tick edits. The replay installs the specified post-write high for that contact and checks its effect at site 8 one tick later. Both detectors use the original samples at every tick. The test suite also reconstructs the fourteen-bit invariant directly from both east extensions and compares it with Lean.

## Lean

The modules end at [CompassQueueFlareReelLatchBridge](../../../Rule30/CompassQueueFlareReelLatchBridge.lean). In the namespace `Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Latch` the principal results are

- `Pool.schedule` and `Round.steps` for every contact, the exact tape and the cyclic tag transition
- `changed` for the two literal edits and free evolution after the first write outside the second write
- `Pool.result` for both quiet branches, the first empty state and both first alarms
- `ordinary` and `serial` for the two handoffs

The two-pair decoder would report two even if three pairs actually survived. All positive survivor counts have the same undisturbed western background. The earlier Reel reader is still needed outside this subfamily. Replacing the external clears by autonomous effects of live data, and representing an unbounded tail, remain open.
