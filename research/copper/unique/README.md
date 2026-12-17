# An exact Canal sender occurs at most once

The [scheduled sampler](../scheduled/README.md) puts a
[Coupler panel](../../../Rule30/CouplerBit.lean) at a particular site and time.
[Copper.uniquePanel](../../../Rule30/CopperUnique.lean) proves that **no ordinary
Rule 30 orbit can contain two such panels**, even at different sites
and with different input bits. This covers all initial rows and leaves
the eastern continuation free.

A panel means a complete phase-4 clock medium through site `d` and
the 30 bits of `0x1810d0c7`, low bit first, at `d+1` through `d+30`.
A finite substring alone can recur. A low at `d+31` sends a packet.
A high leaves the clock silent.

## Why a second panel cannot form

* [Phase](../../../Rule30/CopperPhase.lean) computes the far-west phase of an
  orbit which contains a clock through site `d` in phase `p` at time
  `T`. Its label is `d − 41T + 41p` modulo 533. Equality of labels
  is necessary and sufficient for two initial rows to agree sufficiently
  far west. Thus every later clock on the same orbit must be at some
  `e = d + 41k`. For panels on one ray moving at speed one, the
  candidate dates must agree modulo 533.
* [Barrier](../../../Rule30/CopperBarrier.lean) bounds any complete clock after
  a low input. At elapsed time `T`, station `e` in phase `p` must
  satisfy `T + 129k ≤ 62 + ((p+12) mod 13)`. Otherwise some packet
  already on its way would arrive sooner than the
  [first-contact bound](../../../Rule30/WatchHeadCanalFrontierWindow.lean)
  allows. In particular the new clock cannot extend farther east.
* [Packet](../../../Rule30/CopperPacket.lean) handles a candidate at or west of
  the first panel. At `e = d − 41n`, the original packet is due at
  elapsed time `72 + 129n`. Any candidate panel there precedes the
  arrival. A high would suppress it. A low would have to occur at
  exactly `129n` to give the same first arrival. For positive `n`
  this is 57 ticks after the preceding station receives its packet.
  The third preamble bit at that instant is zero. A panel requires one.
* [Quiet](../../../Rule30/CopperQuiet.lean) handles a high input. During the
  first 42 ticks the forced bits in the [checked path](../../../Rule30/CopperPath.lean)
  rule out a clock extension through the next station and any return
  of the same preamble. The [permanent lock](../../../Rule30/MovingLinkLock.lean)
  then excludes both forever. An intact clock through `d` also excludes
  every candidate panel strictly west of `d`.

## Consequence for universality

The initial preparation itself determines the unique sampling
event if one exists. [Copper.uniquePlug](../../../Rule30/CopperUnique.lean)
shows that changing the chosen date or ray necessarily changes the
prepared row, even if the eastern data are allowed to change.
Reusing the exact panel for repeated negative trials is impossible.
An autonomous construction could still wait for a mark before forming
its **only** panel, or use a receiver that accepts a weaker local
condition. Neither option follows from uniqueness.

Run `lake build Rule30.CopperUnique` for the infinite result and
`python3 -m unittest tests.python.copper.test_copper_unique` for finite checks
of the intermediate words.
