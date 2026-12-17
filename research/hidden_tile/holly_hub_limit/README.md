# What the three-slot Hub remembers

[Hub](../holly_hub/README.md) holds three independent physical
arrivals. Its present carry gate uses **four logical cases** to decide
every later admission. The distinction matters when looking for a way
to store more data.

## The rightmost one determines future writes

Number the slots from 1 at the head to 3 at the tail. Let `r` be the
position of the rightmost one, or 0 for an empty triple.

| r | Triples | First three admissions with carry enabled, mask 0 |
| --- | --- | --- |
| 0 | 000 | 000 |
| 1 | 100 | 100 |
| 2 | 010, 110 | 010 |
| 3 | 001, 011, 101, 111 | 001 |

With any common controller the next admission is
`mask XOR (carry AND r=1)`. A one sets `r` to 3. A zero decrements
`r` down to a minimum of 0. Thus 011 and 101 start with different
head readings, yet the rest of the triple contains the same rightmost
one. Their admissions and alarm traces agree forever and after two
turns their three slots agree forever. The last column shows that
all four cases are needed.

## A quiet clock blocks information from reaching its west

In a radius-one rule the two initial western regions can be identical
up to a fixed boundary. If the boundary cells agree through a chosen
tick, induction on time shows the complete regions to their west still
agree. No bit can cross that boundary without first changing it.

For two Hub rows with the same remaining program and phase, site
−850 can differ only on a missing high. Until their first disagreement
about emptiness, **every site at or west of −850 agrees on every tick**.
In particular the running oscillator cannot simultaneously forward
additional data into the region behind it on this layout.

## Capacity under later intervention

Fix the remaining western control and a common return time. Initial
rows sharing one of the eight Hub packets may differ arbitrarily to
its east. They have identical future readings on all the following
channels, even after any common finite sequence of admission edits.

* The three slots at every return and every pin sample.
* Every ordinary tick of every cell at or west of −850.
* Both fixed alarm tests, including their exact times.

An edit sets the pin to a chosen bit at a specified turn. The next
edit counts turns from the following return. Each comparison of
readings starts after the selected edits have finished. With no edits,
the comparison begins immediately.

Consequently any nine rows at such a return include two indistinguishable
cases. Four independent stored bits would require sixteen distinguishable
cases. After two ordinary turns under common control, even five rows
include two indistinguishable cases.

These bounds use the present return condition and the listed observations.
They leave open a variable position or timing, a changed western program,
or a read channel sensitive to data currently ignored in the east.

## Lean

[Reach](../../../Rule30/HiddenTileHollyHubReach.lean) proves `enough`,
`minimal`, `sameSlots`, `sameAlarm`, `westShield` and `beforeMiss`.
[Limit](../../../Rule30/HiddenTileHollyHubLimit.lean) defines `Equivalent` and
proves `equivalent`, `eight` and `four`. Both files use namespace
`Rule30.HiddenTile.Holly.Home.Hub`.
