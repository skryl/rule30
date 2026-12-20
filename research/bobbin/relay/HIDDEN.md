# Recovering a generated bit after a common register

The [five-state controller](RAIL.md) can access information beyond
its current register. Start from OR(1,y), whose output is always 1.
The next instruction writes **the same entire register** for both y
values. Its three incoming carries and remaining instruction stock
also agree. The following instruction recovers y and combines it
with a fresh z, producing AND, XOR and NOR on three raw sites.

This works on unedited orbits. In a separate diagnostic copy, replace
only the original generated y. All three outputs use that replacement.
The OR stays high and the intermediate register stays fixed.
Earlier rays retain the bit. The result rules out treating the visible
register alone as the whole state at this interface. The example has one
additional accessible bit. An unbounded memory construction remains open.

## A direct comparison of the returned prefixes

```sh
lake build Rule30.BobbinRelayRailHiddenPhysical
python -m research.bobbin.relay.bobbin_relay_rail_hidden
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_rail_hidden.py
```

The script uses equivalent inverse scans to reach each large date.
Bits are packed with the lowest ray first in the low bit.

| y | z | Intermediate rays 72 through 143 | AND | XOR | NOR |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0x6e44288531801e03b2 | 0 | 0 | 1 |
| 1 | 0 | 0x6e44288531801e03b2 | 0 | 1 | 0 |
| 0 | 1 | 0x6e442884f1801e03b2 | 0 | 1 | 0 |
| 1 | 1 | 0x6e442884f1801e03b2 | 1 | 0 | 0 |

## Where the bit lives

At tick t, ray r is site t−r. Use a register for inputs 10 or 11,
followed by the [OR instruction](REENTER.md), a control 1 instruction,
and the desired stock advanced by two extra steps in the moving frame.

1. At tick 2^144−3, rays 40, 41, 42 hold 1,y,0. The next tick takes
   their OR at the middle site. The diagnostic edits only ray 41
   at this first date.
2. At tick 2^145−6, rays 72 to 107 give register 0. Its first three
   carries at ray 108 are 002 for either input. Two deeper carries
   distinguish the possibilities. The five-carry patterns are 00221
   for y=0 and 00212 for y=1.
3. At tick 2^146−8, the first two carries have been consumed.
   They were both cold, so the future stock is restored exactly.
   The entering triples 221 and 212 are ordinary states 4 and 3.
   Ray 110 now supplies z.
4. At tick 2^147−11, rays 118, 110 and 113 give AND, XOR and NOR.
   The following stock and register are ready for ordinary instructions.

[Hidden](../../../Rule30/BobbinRelayRailHidden.lean) checks the
finite tables. [Run](../../../Rule30/BobbinRelayRailHiddenRun.lean)
proves the intermediate equality and recovery.
[Read](../../../Rule30/BobbinRelayRailHiddenRead.lean) proves
the gates and periodic exteriors.
[Physical](../../../Rule30/BobbinRelayRailHiddenPhysical.lean)
places the events and diagnostic on forward Rule 30 rows.

[Longer storage](PROFILE.md) preserves a generated bit through an
arbitrary number of common visible updates and gives a single orbit
with infinitely many scheduled reads.
