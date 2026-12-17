# Anchor · a stationary pair loop with a reusable input

Four fixed sites carry the command readout. Site 2 supplies a clock and a separate vertical alarm. The data sites never move, including on the productive run where each new pair is used to generate its successor forever.

A second result concerns controlled tests. A [Drift Switch](../flare_drift_switch/README.md) veto permanently protects the clock from later changes farther east. **The protective boundary itself can serve as the next input.** After ten ticks it supports this exact pair loop, including arbitrarily many externally driven writes, rereads and restorations.

## Four autonomous inputs

Use the cyclic tag rules (0, 01). At each command remove the head. Only a one appends the current rule. Alternate the phase after each command. The following are ordinary Rule 30 runs from tick zero. The physical detector reports the end of the first 00 at site 2, sampled on every tick.

| Input | Tapes at contacts | Contact ticks | First 00 |
| --- | --- | --- | --- |
| 00 | 00 → 0 → ε | 0, 1, 2 | 5 |
| 01 | 01 → 1 → 01 → 1 → … | 0, 1, 11, 12, … | Never |
| 10 | 10 → 00 → 0 → ε | 0, 1, 3, 4 | 5 |
| 11 | 11 → 10 → 001 → 01 → 1 → 0 → ε | 0, 1, 2, 3, 4, 5, 6 | 16 |

For input ab, install the 12 cells `b1001(¬a)110000` beginning at site 3. The opposite input polarities are deliberate. The right tail is zero. To the left of the patch the [Flare](../flare/README.md) bit at i is B[77+i] with indices taken modulo 143. Only sites 3 and 8 depend on the input.

The site-2 heartbeat is `11110111110` on repeat until a high goes missing. Its first 00 appears strictly after the first empty tape on each halting input. The [signal proof](../../../Rule30/CompassQueueFlareAnchorSignal.lean) also explains why the alarm dates differ. A low second bit launches a faster signal, irrespective of the first bit. With a high second bit, only a high first bit launches. This is a response to the initialized pair.

Moving the installed patch and its four data sites 286q places east for a fixed natural q adds 572q ticks to either finite alarm date. Site 2 stays fixed. All command dates are unchanged.

## How to read a command

At a contact, take sites 3, 4, 8 and 9, adding the common displacement if used. Pack them into bits zero through three in that order. Set bit four when the latest **two** readings at site 2 are both high. Start with the previous reading low. The [table](../../../Rule30/CompassQueueFlareAnchorTable.lean) converts this five-bit key to a tape and phase.

| Keys in time order | Input |
| --- | --- |
| 14, 18, 22 | 00 |
| 15, 16 repeated | 01 |
| 10, 26, 30, 6 | 10 |
| 11, 24, 27, 28, 5, 13, 20 | 11 |

Wait ten ticks after key 16, two after key 26 and one after any other nonempty command. Stop at an empty tape. The [readout proof](../../../Rule30/CompassQueueFlareAnchorRead.lean) verifies the table and timing through exhaustion and forever on 01. The fixed alarm never uses this table.

## The independent write test

On any productive lap, externally replace the two input cells with a chosen pair. One tick later sites 4 and 9 contain ¬b and a. The [transfer proof](../../../Rule30/CompassQueueFlareAnchor.lean) shows that **these are the only two possible differences in the entire next row**. Restore both child sites and the whole row returns to the ordinary trajectory before the next ordinary update. Any sequence of such restored tests leaves the heartbeat unchanged.

On any selected lap leave the final pair in place. The same panel follows its ordinary commands. An alarm, if due, is delayed by exactly eleven ticks per previous lap. The [stream](../../../Rule30/CompassQueueFlareAnchorStream.lean) and [result](../../../Rule30/CompassQueueFlareAnchorResult.lean) proofs also cover changing the child cells directly and returning to the station ten ticks after a Switch veto.

These repeated writes and repairs are external diagnostics. Unassisted operation here has a maximum tape length of three. The open step is to drive the input from an unbounded computation whose exhaustion determines whether a signal is launched.

## Reproduce

```sh
make orbit_fast
python -m research compass_queue_flare_anchor 11
python -m research compass_queue_flare_anchor 01
python -m research compass_queue_flare_anchor 10 --veto 4 --q 2 --history 1101001001
python -m unittest discover -s tests -p test_compass_queue_flare_anchor.py
lake build Rule30.CompassQueueFlareAnchorResult
```
