# Changing a generated message on the finite Apex board

The [finite encoding](../selvedge/README.md) supports a
single-site intervention in any chosen ordinary return. The stationary
register takes a different legal state. The same remainder of the
program still runs and the same period-101 stock resumes on schedule.

For one zero-spin command, toggle site 109 at tick 16432. Both fixed
readers at −884, the sparse test and the full 5,242-sample word,
give the following complete list of starts.

| Initial phase | Ordinary | Edited |
| --- | --- | --- |
| 11 | 18801 | None |
| 0, 4, 13 | None | 18801 |
| 5 | 2109 | 2109 |
| All others | None | None |

The raw columns differ only at tick 18807 in the first two rows.
In the other rows they agree at every tick. A changed state can
therefore be silent at the sensor.

## Arbitrary command position

Let T be the total duration of the preceding commands. For the
selected command with k extra spins, the message has 38 sites.
Its first site is 109 + 7k and the arrival tick is T + 16432 + 70k.
Flip that site alone. The next stationary visit still starts at
T + 16692 + 86k. Its phase is the
[alternate landing](../../../Rule30/TagRelayApexFlip.lean) plus k mod 16.

The new sensor column agrees with the old one through 883 ticks
after this return. For every suffix satisfying the
[raw comparison condition](../../../Rule30/TagRelayApexEcho.lean), the only
differences are at offset 2115 from later visits on which exactly one
register is in phase 5. This includes the final read. For programs
satisfying the [reader condition](../../../Rule30/TagRelayApexBeaconFrame.lean),
both rolling tests find every phase-5 visit and no other starts,
including windows spanning the edit. The raw comparison allows
arbitrary ordinary spin counts. The rolling result covers ordinary
spin counts through 100.

## Replay

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_selvedge_flip 11 0 0
python3 -m research tag_relay_apex_selvedge_flip 5 1 0 0
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_selvedge_flip.py'
lake build Rule30.TagRelayApexSelvedgeFlipCase
```

Arguments are the initial phase, zero-based edit index and successive
spin counts. Each replay compares two physical runs of one board,
checking the message immediately before the edit, every register
value, every sample of the column through release plus 202 ticks
and all complete windows inside that interval.

The namespace is `Rule30.TagRelay.Apex.Selvedge.Flip`.

* [FlipTrace](../../../Rule30/TagRelayApexSelvedgeFlipTrace.lean) proves the
  edit location, physical replacement, future program and common prefix.
* [Flip](../../../Rule30/TagRelayApexSelvedgeFlip.lean) proves `detected` and
  `encoded` at all starts on the edited history.
* [FlipEcho](../../../Rule30/TagRelayApexSelvedgeFlipEcho.lean) proves
  `disagreement` for individual column samples.
* [FlipCase](../../../Rule30/TagRelayApexSelvedgeFlipCase.lean) proves the table
  and the single possible difference for the zero-spin command.
