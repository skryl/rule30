# Reading sixteen-state visits with zero delay

A fixed word at sites −149,961 through +28 reports phase five on the
[stationary table machine](../beacon_long/README.md). The test
uses the present Rule 30 row alone. Check it every tick, including
tick zero. For any sequence of full maps on sixteen labels it matches
exactly at

```
541678 n    when the label after n maps is 5.
```

[Stamp.tables](../../../Rule30/TagRelayApexStampTable.lean) covers an infinite
sequence of maps. Its western input may be nonperiodic.
[Stamp.installed](../../../Rule30/TagRelayApexStampTable.lean) covers finite
programs with common periodic exteriors and an extended final reader.
It includes the last register visit and excludes all later matches.

## What the word contains

The 29 rightmost sites are the phase-five packet (integer 67,291,056,
low bit first). The other 149,961 sites are the same preloaded launch
suffix for all phases. To make the word, preload the receiver's common
western stock and patch at distance 16,324, then concatenate the packet.
This needs neither a transition table nor an input label.

[Stamp.westward](../../../Rule30/TagRelayApexStampCone.lean) proves that all
receivers at distance n have the same last 3,045 + 9n western cells.
Every Bridge table and the extended final reader have enough. Conversely
a literal match allows an arbitrary western completion beyond the strip.
Choose one that launches phase five while keeping the actual eastern
exterior. The light cone for site −884 then agrees with the real orbit
through tick 149,077 relative to the match. This forces every bit of
the [long column test](../beacon_long/README.md) beginning at
offset 2,109. Its soundness excludes false matches, even during a map.
The future samples appear only in the proof.

[Stamp.stream and Stamp.finite](../../../Rule30/TagRelayApexStampRun.lean)
express this argument for any command family meeting the corresponding
length and column bounds. The storage remains a finite register.

## Replay

```sh
python3 -m research tag_relay_apex_stamp 1
python3 -m unittest discover -s tests -p test_tag_relay_apex_stamp.py
```

The [raw check](tag_relay_apex_stamp.py) tests the packet at every tick
in the exact observation interval of a finite suffix. It checks the
whole word at all surviving dates before computing the reference label
history. For the example map \(i\mapsto i^2+3i+1\pmod{16}\) the starts
1, 5 and 0 give a single match at 541,678, a single match at zero and
no match, respectively. [Stamp.replay](../../../Rule30/TagRelayApexStampTable.lean)
proves suffix agreement through the last tested date.
