# An eastern input can reopen Toll on every turn

[East.returnPin](../../../Rule30/PentaTollEastRepeat.lean) proves that a
stationary receiver can repeatedly read fresh data from the
previously unrestricted side of a [Toll](../../penta_toll/overview/README.md) flight.
The sender and the final readout are the same cell, **site −1**.
Everything evolves by ordinary Rule 30. No additional track, edits
or timed inputs are needed.

The theorem describes the physical receiver. It does not give a
recurrence for the three eastern cells that feed it. In particular
the [Mirror](../../penta/mirror/README.md) requirement of returning an unbounded
stream of prescribed bits at dilated dates is open.

## What the new receiver reads

Use a turn length of 69,537 ticks. The program selects a standard
or open receiver on each turn. In the example below the register
sends its current bit and the controls then reset it to packet 2.
Every enabled turn performs the following operation, regardless of
all earlier reads.

| Relative tick | Sites | Operation |
| ---: | --- | --- |
| 8 | −1 | Emit the current bit from packet 3 or 4 |
| 10,205 | −4,707 through −4,700 | The same packet 2 on either input |
| 69,106 | 166 through 170 | Observe 0, 1, b, c, d |
| 69,108 | 168 | Ordinary Rule 30 computes g = b AND (c OR d) |
| 69,537 | 0 through 7 | Recover packet 3 for g = 0 or 4 for g = 1 |
| 69,545 | −1 | The next turn emits g |

The [first two steps](../../../Rule30/PentaTollEastPin.lean) use only the
five cells shown. The three operands are unconditioned raw
eastern cells. The [426-site face](../../../Rule30/PentaTollEastCore.lean)
is entered at the original Compass contact. A [checked prefix](../../../Rule30/PentaTollEastChart.lean)
leaves a 24-bit message after 314 ticks. All branches present the
same two western cells to the pending control stream.
[Nine commands](../../../Rule30/PentaTollEastSignal.lean) complete the
conversion. Site 7 of the result is g. The entire next western
program is preserved.

There is a second [landing](../../../Rule30/PentaTollEastLand.lean) with
five possible outputs. The same raw gate is active on packet 2
alone. The other cases pass through a fixed map.

| Packet before the flight | Compass label | Five-state landing | Direct landing |
| ---: | ---: | --- | --- |
| 0 | 5 | 3 | 4 |
| 1 | 7 | 4 | 4 |
| 2 | 0 | 0 or 2 according to g | 3 or 4 according to g |
| 3 | 1 | 1 | 4 |
| 4 | 6 | 4 | 4 |

[Stream](../../../Rule30/PentaTollEastStream.lean) composes these receivers
and ordinary protected turns with arbitrary certified control cards.
[Period](../../../Rule30/PentaTollEastPeriod.lean) gives one fixed periodic
western tail and a blank right tail for each ultimately periodic
control program. Both the initial packet and a finite eastern word
can vary with the input. A program can listen on every turn forever.

## Finite causal experiments

The [raw replay](penta_toll_east.py) supplies a finite light cone
for the requested turns. A schedule of 0s and 1s selects ordinary
and open turns. The only difference between the two initial boards
is site 7. A separate diagnostic can invert just the emitted bit
at site −1 on tick 8. Both experiments use the same controls and
the same finite eastern patch.

```sh
make orbit_fast preload_fast
python -m research penta_toll_east 1 --compare
python -m research penta_toll_east 01 --compare
python -m research penta_toll_east 0000000000000001 --compare
python -m unittest discover -s tests -p test_penta_toll_east.py -v
lake build Rule30.PentaTollEastRepeat
```

For one turn the unedited inputs produce 01010 and 01101 at
sites 166 through 170. They return low and high respectively.
Inverting the first emission instead gives 01111 and 01010.
Inverting site 168 alone at tick 69,106 also swaps the two
returned answers. The ordinary protected receiver ignores this
last change.

The replay includes common patches for 1, 2, 4, 8 and 16 turns.
For each selected delay only the last receiver opens. Every packet
at the intermediate turn boundaries is 2 for both inputs. With
16 turns, the bit sent at tick 8 returns to the same site at tick
1,112,600. The single diagnostic inversion swaps both results.

These finite comparisons are simulation evidence. Different delays
use separately chosen common patches. The Lean result covers all
turns of the receiver and its exact raw inputs. It does not assert
that g copies an earlier emission for arbitrary delays, or that
the usual Toll halt detector is correct on this altered program.
