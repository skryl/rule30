# Recognize a flag on the first Flare contact

The [FlareMark](../../coupler/flare_mark/README.md) emitter writes the four logical
bits `0110` and consumes the leading zero. On this installation a
finite-state observer can decide **at the first catch** whether the
generated bits survived intact. The observer rejects all fifteen other
four-bit writes and all seven changes to the remaining three bits
after the pop. Every one of those twenty-two changes still triggers the
ordinary heartbeat alarm.

## Two passive selectors

Use the same installation for either test. Set a = 9 + 13n for any
natural n. Watch a−6, a−3, a+9 and a+10 continuously, starting at tick
zero. Stop as soon as all four read zero together.

* Read a+17 and a+18 on that very tick. Accept exactly `10`.
* Alternatively, keep the last 24 readings of a+10. Accept if that
  cell was low 24 ticks before the stop.

The six-cell version needs a single armed bit. The four-cell version
uses a short delay line. These are external readouts of the Rule 30
orbit. Neither uses a launch date, a moving coordinate or a deadline.
[Radio](../../coupler/flare_radio/README.md) provides a different tradeoff at n = 0,
recovering all four write bits using later readings at site 2 alone.

On the natural high input the first stop occurs at 1230. The precursor
at 1206 is physically effective. In a separate experiment, flipping
only that low cell at a+10 delays the first spatial alarm from
1261 + 26n to **2240 + 26n**. The unaltered zero input never stops.

## Before and after the pop

The moving taps on the positive orbit read `0110` at tick 170 at
offsets 189, 188, 186 and 183 from a. Follow the same orbit through
its next Queue move. At tick 182 the logical queue is `110`.
The remaining **raw cells** at offsets 200, 198 and 195 read `010`.
The leading cell is low for this high head. All diagnostic runs
replace only the indicated bits at one of the two instants, leaving
every other site and the entire earlier history intact.

| Raw bits at 182 | First stop | Both selectors |
| --- | ---: | --- |
| 000 | 999 | Reject |
| 001 | 1131 | Reject |
| 010 | 1230 | Accept |
| 011 | 1461 | Reject |
| 100 | 1021 | Reject |
| 101 | 889 | Reject |
| 110 | 1021 | Reject |
| 111 | 999 | Reject |

The [four-bit table](../../coupler/flare_mark/README.md#isolating-the-four-generated-bits)
and this one share the ordinary case. The [certificate](../../../Rule30/CompassQueueFlareHeraldTrace.lean)
checks both selectors on all 23 distinct positive histories, including
their individual pulse and first spatial alarm times.

## Seven missed signatures

On the same positive orbit, sites a+8 through a+13 read the
[packet](../flare_resend_train/README.md) `111101` at exactly
83, 677, 754, 985, 1040, 1084, 1150 and 1229 through the tick before
the catch. The first seven complete at phase 7 modulo 11. The last
completes at phase 9 and trips the receiver. The unaltered zero
input never produces the signature. Counting signatures alone would
be ambiguous. The replay with the three-bit replacement `011` also
observes eight signatures through its own catch.

The [moving proof](../../../Rule30/CompassQueueFlareHerald.lean) continues
through arbitrarily many generated flags. The stationary classification
covers the first catch only. It establishes neither a reusable receiver
nor silence on every possible nonflag program.

## Verification

[Pulse](../../../Rule30/CompassQueueFlareHeraldPulse.lean) proves the packet
history and precursor intervention. [Edit](../../../Rule30/CompassQueueFlareHeraldEdit.lean)
checks exact support and raw replacement values. The [result](../../../Rule30/CompassQueueFlareHeraldResult.lean)
covers both selectors from the initial row in the ordinary and altered
histories. The [replay](compass_queue_flare_herald.py) independently
computes ordinary light cones through 2240 + 26n. Only the proof
extends the silent control to every tick.

```sh
lake build Rule30.CompassQueueFlareHeraldResult
python -m research compass_queue_flare_herald --links 3
python -m unittest discover -s tests -p 'test_compass_queue_flare_herald.py'
```
