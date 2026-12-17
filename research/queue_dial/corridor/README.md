# One moving tap crosses many working vetoes

On a single Rule 30 trajectory a moving Binary tap passes a different
live switch on **every strobe in an arbitrarily long interval**. A
packet is already approaching from the east. Every switch is high.
Clearing just one on a fresh diagnostic copy prevents the packet
from reaching site zero. The complete column then follows its ordinary
period-13 clock forever. No edits occur on the actual run, where a
stationary observer sees the first vertical `000` one tick after the
packet arrives.

This is a way to **block** a signal at any of several dates. It
still needs an incoming packet and a prepared finite interval.
In particular the result does not say that the packet originates
in a generated Queue mark.

## The two clocks

Use the [Canal](../../watch_head_canal/overview/README.md) western field and an eastern
blank tail. At the packet date the next 16 cells are `0xADB`, then
the Binary program `(001, 010, ε)` in increasing site order. Its
moving header repeats in two ticks. A strobe period of 1,066 ticks
preserves the same raw taps because the extra factor 533 is odd.

Take that packet date and position as temporary origins. At station
`b = −41r` the packet first arrives after `129r` ticks. Until the
next station east is struck, station b has ordinary phase
`11 + r + t` modulo 13. At phase one the high at b+6 can be cleared
to put the first eleven cells into the [closed set](../../../Rule30/WatchHeadCanalSafe.lean).
Higher data, including the incoming packet, can never open it.

A ray starting at `−d` meets that switch at `t = d + 6 − 41r`.
Choosing r congruent to d+3 modulo 13 selects phase one. Adding
26 to r moves the meeting one full strobe earlier. A sufficiently
deep ray admits as many such meetings as desired. The fixed packet
and header determine d before any choice of date. The preparation
uses a common inverse strip to place the whole interval, including
the correct stationary prehistory from tick zero.

[Band.long](../../../Rule30/QueueDialBandResult.lean) proves the arbitrary
interval claim. [Band.issued](../../../Rule30/QueueDialBand.lean) verifies
the raw parse and next move **if** the indicated nonempty command
falls in the interval. It does not guarantee that a given program
uses any particular switch.

## Independent input pins

A second result holds on the same preparation. Site `533j+7` starts
low for each allocated initial pin. Set any subset high. If at
least one is high, the westernmost high closes a permanent lock.
All remaining choices are free. With all pins low the packet reaches
the receiver. This tests every assignment to an arbitrarily large
bank of independent input bits. The pins are external initial data,
separate from the subsequent moving tap.

## Checks

```sh
lake build Rule30.QueueDialBandResult
python3 -m research queue_dial_corridor
python3 -m unittest discover -s tests -p 'test_queue_dial*.py'
```

The replay starts at the packet, using ray offset 11,000 and 210
links. The first alarm ends at 27,091. Three single-cell changes
on separate copies each restore the observed clock throughout the
test. It also exercises all eight assignments to three initial pins.
The proofs of the moving clock, inverse preparation and infinite
quiet futures are in [PassageClock](../../../Rule30/QueueDialPassageClock.lean),
[Passage](../../../Rule30/QueueDialPassage.lean), [Corridor](../../../Rule30/QueueDialCorridor.lean)
and [Bank](../../../Rule30/QueueDialBank.lean).
