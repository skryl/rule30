# How a generated bit selects the next append

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [A generated borrow chooses a live cyclic-tag append](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find TAG_RELAY
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Reading a three-bit register return without a clock](dial/README.md) | [tag_relay_dial.py](dial/tag_relay_dial.py) | [1 of 5](../../Rule30/TagRelayVetoDial.lean "Rule30.TagRelayVetoDial") |
| [The true cyclic tag head on every return](head/README.md) | [tag_relay_head.py](head/tag_relay_head.py) | [1 of 7](../../Rule30/TagRelayHeadOld.lean "Rule30.TagRelayHeadOld") |
| [A fixed stop word on the infinite head stream](head_stream/README.md) | [tag_relay_head_stream.py](head_stream/tag_relay_head_stream.py) | [1 of 7](../../Rule30/TagRelayScope.lean "Rule30.TagRelayScope") |
| [A lossless test of three stored bits](lens/README.md) | [tag_relay_lens.py](lens/tag_relay_lens.py) | [1 of 3](../../Rule30/TagRelayLensRaw.lean "Rule30.TagRelayLensRaw") |
| [Reusing both kinds of generated head](loop/README.md) | [tag_relay_loop.py](loop/tag_relay_loop.py) | [1 of 4](../../Rule30/TagRelayLoopAlarm.lean "Rule30.TagRelayLoopAlarm") |
| [A generated borrow chooses a live cyclic-tag append](overview/README.md) | [tag_relay.py](overview/tag_relay.py) | [1 of 4](../../Rule30/TagRelayInstall.lean "Rule30.TagRelayInstall") |
| [One physical permit for a whole cyclic-tag appendant](permit/README.md) | [tag_relay_permit.py](permit/tag_relay_permit.py) | [1 of 10](../../Rule30/TagRelayPermitExperiment.lean "Rule30.TagRelayPermitExperiment") |
| [Sixteen possible four-bit values on one eastbound channel](sixteen/README.md) | [tag_relay_sixteen.py](sixteen/tag_relay_sixteen.py) | [1 of 3](../../Rule30/TagRelayTransit.lean "Rule30.TagRelayTransit") |
| [Reading sixteen four-bit packets at the launch site](sixteen_alarm/README.md) | [tag_relay_sixteen_alarm.py](sixteen_alarm/tag_relay_sixteen_alarm.py) | [1 of 4](../../Rule30/TagRelaySixteenWave.lean "Rule30.TagRelaySixteenWave") |
| [All sixteen guarded packets return to the same four sites](sixteen_return/README.md) | [tag_relay_sixteen_land.py](sixteen_return/tag_relay_sixteen_land.py) · [tag_relay_sixteen_message.py](sixteen_return/tag_relay_sixteen_message.py) · [tag_relay_sixteen_return.py](sixteen_return/tag_relay_sixteen_return.py) | [1 of 9](../../Rule30/TagRelaySixteenEnding.lean "Rule30.TagRelaySixteenEnding") |
| [Three rule cycles suffice on the canonical register](stock/README.md) | [tag_relay_stock.py](stock/tag_relay_stock.py) | [1 of 8](../../Rule30/HiddenTileHollyQueue.lean "Rule30.HiddenTileHollyQueue") |
| [Two alarms on the same Rule 30 orbit](twin/README.md) | [tag_relay_twin.py](twin/tag_relay_twin.py) | [1 of 7](../../Rule30/TagRelayTwinRun.lean "Rule30.TagRelayTwinRun") |
| [Remembering the generated mark after deletion](veto/README.md) | [tag_relay_veto.py](veto/tag_relay_veto.py) | [1 of 8](../../Rule30/TagRelayVetoPair.lean "Rule30.TagRelayVetoPair") |
| [Two physical bits can veto a queue operation](veto_fixed/README.md) | [tag_relay_veto_fixed.py](veto_fixed/tag_relay_veto_fixed.py) | [1 of 6](../../Rule30/TagRelayVetoPins.lean "Rule30.TagRelayVetoPins") |
