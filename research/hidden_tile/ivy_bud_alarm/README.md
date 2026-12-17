# Two generated symbols, one hidden bit and one stationary clock

Fix the four cyclic appendants **(1, 1, ε, 11)** and mark phase 3.
Start the tag machine on ab followed by 4n zeros. The first two
steps write a one for each high input. Phase 2 deletes the first
generated one, if present. Only a second generated one reaches
the productive phase. This happens after n missed visits to phase 3.

On a single [Bud](../ivy_bud/README.md) installation for each n,
read **only site zero**. The two independent input sites are 16856
and 16857. One temporal word detects exhaustion. Another reports
each generated visit to the marked phase, including on an infinite run.
Both are tested at all ticks. The controls and detector words for
a given n are common to all four cases.

| Input pair | First empty source step | Marked source steps | First parity report |
| --- | ---: | --- | ---: |
| 00 | 4n+2 | None | P−1 |
| 01 | 4n+3 | None | P+24616 |
| 10 | 4n+3 | None | P+24483 |
| 11 | Never | 4n+3+4k for every k ≥ 0 | Never |

Here P = 194945+219(4n+2). Report ticks in this table include
the last sample used. The formal predicates index the first sample.
Import `Rule30.HiddenTileIvyBudZero`. The main theorem is
[Block.experiment](../../../Rule30/HiddenTileIvyBudResult.lean) under
`Rule30.HiddenTile.Ivy.Bud`.

## The pending symbols

Use 4n as the storage parameter of Bud. After the initial reset,
number the holds u = 0 through 4n. At hold u read the bit at

    tick = 194945 + 180(4n+2) + 39(u+1)
    site = 16866 + 18(4n+1−u).

For 01, 10 and 11 the source tape at step 2+u consists of
4n−u zeros, one mandatory generated 1 and a second 1 exactly
when this cell is high. For 00 there are only the zeros and
the cell is low. The [queue proof](../../../Rule30/HiddenTileIvyBudQueue.lean)
uses the location to count the zeros. The [00 proof](../../../Rule30/HiddenTileIvyBudZero.lean)
accounts for the missing mandatory symbol. Only the distinction
between one and two waiting symbols is needed by the next write.

The source at 4n+3 has a singleton 1 precisely when this bit is
high. The next raw writer reads it at P+15977 at site 1640.
Every subsequent four source steps have the same relation to the
following turn. With 11 the first source cycle is long and all
later cycles have length four. The hardware keeps the same number
of holds even on the short cycles. The Queue apertures implement
the physical writers and their children. The correspondence to
the four-rule source groups several source steps per physical
turn. The hold steps use the hidden cell and their position.

## The all-time tests

Let Z and H be the first P samples at site zero starting Bud in
the ordinary packets 00 and 11 respectively. Their lengths depend
on n. Their definitions use fixed reference seeds, independent of
the input. The [clock proof](../../../Rule30/HiddenTileIvyBudClock.lean)
shows that Z and H differ at exactly 24483, 24517 and 24616.

* **Exhaustion.** Search for Z. On a halted branch the whole word
  is present starting at P. On 11 even a rotation of Z is impossible
  because H and Z have opposite parity. Testing only the parity
  of a sliding P-tick window against the parity of Z also works.
  [Ready.parityAt](../../../Rule30/HiddenTileIvyBudBreak.lean) gives every
  match. On 10 the match starts at offsets 24484 through 24517
  and at every offset from 24617 onward. On 01 it starts at every
  offset from 24617 onward. On 00 it holds from the beginning.
* **Marked one.** Search for HH. The only starting ticks are
  kP on input 11. The last bit arrives at (k+2)P−1. One copy of H
  alone could also occur on 10. [Phase](../../../Rule30/HiddenTileIvyBudPhase.lean)
  uses the long period-101 stretch to prove the least period on
  11 is exactly P. This excludes every other starting phase.

On 11, flip an occupied writer, its generated child or the single
hidden cell during any hold of any turn k in a separate copy.
[Loaded.critical](../../../Rule30/HiddenTileIvyBudResult.lean) proves that
HH no longer starts anywhere at or after kP and Z starts at
(k+1)P. On 10, changing the hidden cell during any first hold
restores all productive reports starting with the next turn.

The input length fixes the hardware delay, western periodic
background and observation windows. The source program stays
fixed. This example has a bounded number of mutable bits. It
does not give a detector of constant length across n or a
general unbounded queue.
