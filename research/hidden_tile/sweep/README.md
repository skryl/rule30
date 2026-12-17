# Rearming after both comparison outcomes

The same stationary detector can now report **more than once in
one autonomous run**. Every comparison recovers the next one at a
fixed time, including after an actual full report. No one edits
the row or resets the detector. The 171 physical sites −170 through
0 are checked every tick.

[Sweep.output](../../../Rule30/HiddenTileSweepCode.lean) proves that each
comparison window contains a full report exactly when its word has
too few ones. There are no assumptions about the earlier outcomes.
The list can have arbitrary length, word lengths and thresholds.
The initial row is a finite patch between fixed 728-bit and 26-bit
periods. [Sweep.later](../../../Rule30/HiddenTileSweepCode.lean) proves the
full detector silent after completion and the [14-tick false alarm
train](../siren/README.md) present from then on, even following
a reporting list.

If every shortfall is at most one, [Sweep.everyTick](../../../Rule30/HiddenTileSweepOutput.lean)
gives the **entire set of firing ticks**. Each reporting stage
produces exactly one. This includes the NOR of each of an arbitrary
sequence of finite bit strings, all at threshold one. The clock
times describe the result. The detector itself is just a spatial
word, with no sampling schedule. For larger possible shortfalls
the first report in each reporting window is exact, and there
may be additional hits inside that window.

## Timing and placement

For a word of length n, threshold k and population h, let T be
the original [comparison cutoff](../curtain/README.md). Define

~~~text
T = 116 · 34(n + 1) + 7140n + 1326k
d = max(0, 170k − 136)
G = 10 + 9(⌊m/2⌋ + 10)
~~~

Here m = 739 + 1684n′ for a next word of length n′. Use m = 108
for the terminal field. Every command occupies a half-open time
interval of length T + 9d + G. All positions and delays depend
only on lengths and thresholds. The first hit for h < k occurs
at relative tick 116 · 34(n + 1) + 1156 + 7140n + 1326h.
For a shortfall of one this is T − 170.

[Sweep.exposed](../../../Rule30/HiddenTileSweepPacket.lean) proves that all
input bits are literal 8280-site packets when reached, including
after earlier reports. [Sweep.independent](../../../Rule30/HiddenTileSweepPacket.lean)
proves that one first-word replacement at fixed continuation edits
only its packet in the initial row. Later words are installed by
inverses, as in the earlier comparison machine.

The [signed version](../../../Rule30/HiddenTileSweepOutput.lean) checks
each word and its complement, reporting any nonzero signed total.
For N total signs the patch uses at most 39403 + 3894000N sites.

## How a reporting command recovers

At least T − d ticks of the upper [comparison clock](../../../Rule30/HiddenTileSweepClock.lean)
are protected for every possible input. The remaining ticks may
see actual signal damage. [Sweep.recover](../../../Rule30/HiddenTileSweepPartial.lean)
shows that an inverse using the nominal clock is still exact
strictly west of −2d at time T. This is an ordinary light-cone
statement. It imposes no actual clock condition on those d ticks.

At T the undamaged region contains a [longer alternating
stripe](../../../Rule30/HiddenTileSweepCoat.lean). Each group of nine
ticks grows its eastern end by two sites even against arbitrary
eastern data. Allocate 9d ticks for this expansion. A second
inverse below the protected stripe reconstructs the normal
recovery row in that interval. The [ordinary recovery](../../../Rule30/HiddenTileSweepStage.lean)
then completes in G ticks. Consequently every [later comparison](../../../Rule30/HiddenTileSweepChain.lean)
is reached.

For a deficit of one only the last 34 comparison-clock ticks
may have been corrupted. For six ticks immediately after the
hit, overlap forbids a second one. From T − 163 through T, the
[actual inverse history](../../../Rule30/HiddenTileSweepTrace.lean)
disagrees with at least one of the first seven marker bits at
every tick. A [finite certificate](../../../Rule30/HiddenTileSweepSieve.lean)
checks those conflicts. The remaining time is protected by the
stripe and the incoming guard. This proves [single-tick output](../../../Rule30/HiddenTileSweepExact.lean).

The sequence of comparisons is supplied before launch. The result
of one comparison does not yet write or select the next one.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_sweep --strict 0=1 1=1 0=1
python3 -m research hidden_tile_sweep --strict 00=2 1=1 0=1
python3 -m research hidden_tile_sweep 00 11
python3 -m unittest discover -s tests -p 'test_hidden_tile_sweep.py'
~~~

The [replay](hidden_tile_sweep.py) checks every sampled detector
tick and every reached comparison patch, including those following
a genuine report. As with the terminal field, the default keeps
the suffix containing the sampled light cones. Use `--full` for
the entire fixed-background installation.

| Input | Completed recoveries | All full reports through completion plus 42 |
| --- | --- | --- |
| Strict 0=1, 1=1, 0=1 | 27659, 55318, 72564 | 16184, 71502 |
| Strict 00=2, 1=1, 0=1 | 41599, 69258, 86504 | 27268, 85442 |
| Signed 00, 11 | 46321, 92642, 138963, 167293 | 27268, 166231 |
