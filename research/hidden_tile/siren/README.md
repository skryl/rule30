# A fixed 14-tick train of false alarms

For any finite list of population comparisons, the 171-site
[comparison detector](../curtain/README.md) fires exactly when
some word has too few ones. In this version every passing list
ends in a physical cycle with a **false short alarm every fourteen
ticks forever**. All programs and all inputs use the same western
728-bit period and the same eastern 26-bit period.

[Siren.correct](../../../Rule30/HiddenTileSirenCode.lean) proves the full
detector criterion. [Siren.first](../../../Rule30/HiddenTileSirenCode.lean)
preserves the original exact first time. Write D for the time
through all stages, calculated using lengths and thresholds.
The [new machine](../../../Rule30/HiddenTileSirenChain.lean) uses the same
timing for every transition between queries. Its final recovery
takes 586 ticks. Set D = 0 for an empty program.

On a passing list [Siren.falseAlarms](../../../Rule30/HiddenTileSirenCode.lean)
proves both of the following.

* For every tick t, the broad marker on sites −170 through 0 is
  absent.
* For every t ≥ D, the short marker `0010101101010` on sites
  −12 through 0 is present **if and only if** t mod 14 = 12.

[Siren.signedCorrect](../../../Rule30/HiddenTileSirenCode.lean) checks any
supplied list of signed words for a nonzero total in any word.
[Siren.balanced](../../../Rule30/HiddenTileSirenCode.lean) gives the
recurring short alarms when all these totals vanish. For N signs,
the full initial patch has at most 39403 + 3630000N sites. The
installer uses no count or test result. With fixed continuation,
a sign change in the first comparison replaces exactly its own
8280-site packet by [Siren.independent](../../../Rule30/HiddenTileSirenCode.lean).
As before, later assignments are exposed by recovery from their
inverse encodings.

## The repeating field

Pack one 14-tick temporal column per integer with tick zero in the
lowest bit. Start at site 87 with C = 8191, thirteen ones followed
by a zero. For a column C and its eastern neighbor E, calculate
the column to the west by the inverse local rule.

~~~text
W = rotate_right_14(C, 1) XOR (C OR E)
~~~

Use E = 0 for this initial calculation. Store the resulting columns
from site 87 toward the west. After nine columns the next 728
repeat. A [finite check](../../../Rule30/HiddenTileSirenCheck.lean) and
[periodic extension](../../../Rule30/HiddenTileSirenField.lean) verify every
spatial update strictly west of 87.

The calculation at site 87 assumes a zero neighbor only when C
is zero. The actual eastern neighbor is never forced. At the
thirteen high ticks the local OR ignores that neighbor. During
the last nine of those high ticks, the [nine-step growth
lemma](../../../Rule30/HiddenTileRestartGrowth.lean) puts a zero at site 88
in time for the low tick. [Siren.runs](../../../Rule30/HiddenTileSirenMotion.lean)
therefore proves exact repetition at **every site through 87**
with an arbitrary initial continuation at sites 88 and above.

To start partway through a period, include the nine extra bits
`010101010` at sites 88 through 96. [Siren.activate](../../../Rule30/HiddenTileSirenPhase.lean)
verifies the initial ticks and the switch to autonomous protection.
A [finite history check](../../../Rule30/HiddenTileSirenEntry.lean) covers
the last 102 ticks before recovery for each of the fourteen
possible phases. The [phase-zero variant](../../../Rule30/HiddenTileSirenQuiet.lean)
also allows recovery without those extra bits.

## Why the backgrounds can be fixed

Every phase has frequent `010` in the western periodic portion.
When an output contains `010` at j through j+2, the predecessor
at j−1 is one regardless of the eastern continuation. The next
predecessor bit to the west is then determined. This
[synchronization](../../../Rule30/HiddenTileSirenSync.lean) bounds the
extra width needed for one inverse step by 66 sites.

Choose terminal phase D mod 14. After all inverses, every site
strictly west of −66D agrees with phase zero. The finite
[encoding](../../../Rule30/HiddenTileSirenWest.lean) starts at the greatest
multiple of 728 no larger than −66D. Both periods are explicit
and independent of every query.

The periodic behavior after the comparisons is a terminal cycle.
The [infinite comparison construction](../curtain_stream/README.md)
instead tests a supplied stream of queries and can continue
exposing new comparison slots. Neither construction generates
additional queries from the earlier answers.

## Ordinary replay

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_siren
python3 -m research hidden_tile_siren --strict --full 1=1
python3 -m research hidden_tile_siren 01
python3 -m research hidden_tile_siren 11
python3 -m unittest discover -s tests -p 'test_hidden_tile_siren.py'
~~~

The [replay](hidden_tile_siren.py) checks every detector tick
through D + 42 by default. On a passing list it also checks every
site from −649 through 87 on every sampled terminal tick. The
`--full` option builds the entire patch. The default builds only
the suffix containing every sampled light cone. Each inverse
uses only terminal bits at or east of its ray, so omitting the
unused western sites preserves all samples. Reported dimensions
refer to the full installation in both modes.

| Input | D | First full report | Short alarms in sampled terminal cycle |
| --- | --- | --- | --- |
| Empty | 0 | none | 12, 26, 40 |
| Strict 1=1 | 16940 | none | 16952, 16966, 16980 |
| Signed 01 | 74039 | none | 74044, 74058, 74072 |
| Signed 11 | 74039 | 73283 | no terminal guarantee |
