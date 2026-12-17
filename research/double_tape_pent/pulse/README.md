# Four readings of site −535 detect every zero output

The [five-state stationary port](../overview/README.md) supports all
3,125 maps from five values to five values. Use **any sequence** of
ten-command maps. After installation, monitor only site **−535** and
check this rule on every tick t for which the four samples exist.

| Tick | t − 4,781 | t − 4,680 | t − 101 | t |
|---|---:|---:|---:|---:|
| Required bit | 1 | 0 | 0 | 1 |

The test fires **exactly at 6,566i + 6,034** when pass i outputs
zero. Ticks and passes start at zero. The detector needs neither date
nor pass number. It works during startup, around boundaries and after
any number of empty passes. The sequence of maps need not repeat.

## Why two pairs work

Within a pass the [column theorem](../column/README.md) fixes
every reading from offset 1,118 onwards. A background with period 101
covers offsets 1,118 through 6,032, with one possible exception.
At 1,253 an output of zero inserts a high into a low position. The
end of the pass has its own pattern beginning at 6,033.

Write s for the first tick being tested. The second pair is a guard.

* If s falls in offsets 0 through 1,117 or 5,932 through 6,565,
  then s + 4,680 and s + 4,781 land in uninterrupted background
  in the same pass or the next. Those readings agree, ruling out 01.
* Otherwise the first pair lies completely inside the repetitive
  region. The only possible 10 at separation 101 starts on the
  inserted high. A high at the second position has the wrong polarity.
* At the true start 1,253, the four offsets are 1,253, 1,354,
  5,933 and 6,034. The last two give the guard 01.

[Pulse.View.pass](../../../Rule30/DoubleTapePentPulse.lean) proves these cases.
[Pulse.clock](../../../Rule30/DoubleTapePentPulsePackets.lean) identifies a
one-to-one correspondence with the spatial empty alarm, 4,916 ticks
earlier. The four readings remain valid even if the first 1,118 bits
of **every** pass are arbitrary. That stronger condition matters when
a freshly written packet has been changed.

## How soon can the test report?

With arbitrary loading bits, tick 6,034 is the earliest guaranteed
confirmation of a first-pass zero by a time-independent sliding window.
[Pulse.lowerBound](../../../Rule30/DoubleTapePentPulseDelay.lean) constructs a
zero-output trace whose entire prefix through 6,033 also occurs on a
silent trace starting at 6,364. The latter shifts the next background
by 202 ticks, hiding the would-be pulse inside its loading interval.
The two witnesses satisfy the abstract column conditions. They are
not asserted to be actual Rule 30 rows.

A known program can admit a faster test. The
[eleven-sample word](../column/README.md) finishes at 1,260
on the certified [three-appendant relay](../../double_relay/port_column/README.md).
For an arbitrary command it can occur prematurely. For example,
the map (0,0,1,1,0) from state 2 outputs 1 and gives that word at
ticks 472 through 482. The Python enumeration below finds early hits
for **348 of 3,125** maps. The four-reading proof uses no enumeration.

## A generated bit changes when the detector fires

For the [variable-length return](../../double_relay/port_serial/README.md), let
W and V be nonempty binary words with V ending in 1. Put
P = |W| + |V| + 2. Apply the same rule to all three traces.

| Experiment | Ticks reported for all j ≥ 0 |
|---|---|
| Input 11, no change | None |
| Input 01, no change | 6,566 (\|V\| + 2 + j) + 6,034 |
| Input 11, reverse −301 at tick 6,566 Pk + 663 | 6,566 (Pk + \|V\| + 2 + j) + 6,034 |

The two initial rows differ at −2 only. For k ≥ 1 the reversed cell
is part of a regenerated pair. It determines whether the next return
contains WV or V. All three experiments share the same lower commands.
[Column.correct and afterEdit](../../../Rule30/DoubleRelaySerialColumn.lean)
cover every tick, even when the four observations straddle the edit.
Only the head and a choice of two templates are stored dynamically.

```sh
lake build Rule30.DoubleTapePentPulseDelay Rule30.DoubleRelaySerialColumn
make orbit_fast preload_fast
python3 -m research double_tape_pent_pulse --all-maps
python3 -m unittest tests.python.double_tape_pent.test_double_tape_pent_pulse
```

With W = 10 and V = 1, the short run reports first at 25,732.
On the long run, flipping the first regenerated high at tick 33,493
makes the first report occur at 58,562.
