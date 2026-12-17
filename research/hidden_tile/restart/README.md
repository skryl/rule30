# Using a tied pulse to start another comparison

A tie in the [nine-site count test](../difference/README.md)
can expose a second complete comparison, and the process can repeat.
The detector remains the word `010101101` at sites −11 through −3.
One initial row drives the entire sequence with no interventions,
resets by an observer or externally supplied boundary values.

The first record is an arbitrary finite word and a nonnegative
threshold. It may be followed by **any number of records of up to
four bits each**, with independent thresholds. The detector fires
if and only if at least one record has a different number of ones
than its threshold. With the threshold set to half of an even
record length, this tests its signed sum for nonzero.

[Restart.any](../../../Rule30/HiddenTileRestartCode.lean) proves the result.
[Restart.machine](../../../Rule30/HiddenTileRestartChain.lean) supplies the
simulation invariant for the list of certified comparisons. On
an equal count the machine drops the first record. The proof
identifies the entire next installed row, up to an irrelevant
eastern continuation, and excludes every intervening detector
tick. On a mismatch the detector eventually fires. After the list
is exhausted the alternating stripe makes the detector silent.
[Restart.firstReport](../../../Rule30/HiddenTileRestartReading.lean) gives
the exact first report time. Add each preceding tied record's full
duration to the first-hit time of the first mismatched comparison.

The proof works for any further records equipped with a quiet
entry certificate. Explicit certificates are provided for two and
four data bits, allowing shorter inputs by zero padding. There is
no bound on the number of entries. A uniform way to obtain these
certificates for arbitrary later lengths remains open. This is a
comparison sequence installed in advance. It does not append new
records during execution.

## A physical handoff

At time T = 1258 + 7140n + 1326k for a record of n stored bits
and threshold k, a tied pulse reaches site −14. Ten ticks later
the stationary alternating stripe extends through −4. In the
standalone test the stripe continues indefinitely west. Here we
replace a distant western part of it by a finite encoding of
the remaining records.

The right edge of a stripe ending in one advances **at least two
sites every nine ticks**, regardless of the unknown eastern row.
[Bar.grow](../../../Rule30/HiddenTileRestartGrowth.lean) checks the eleven
adjacent sites in all 2048 possible states and proves the ordinary
Rule 30 update for the check. The finite stripe can lose one site
on the west each tick. These two bounds leave a [known interval](../../../Rule30/HiddenTileRestartBelt.lean)
for the next installation.

Let the next row's eastern edge, excluded, be m−11. Put

~~~text
G = 10 + 9(⌊m/2⌋ + 10)
A = m − 11 − G.
~~~

At T the incoming region ends immediately west of A. Over the
next G ticks the advancing coordinate A+u stays inside the known
alternating region. The installer [inverts two intervals](../../../Rule30/HiddenTileRestartLoad.lean)
before the run.

1. Invert the desired next row for G steps against the alternating
   pairs. This gives the part west of A at time T.
2. Preserve the contact and stripe from A through −15. Invert the
   combined lower row for T steps against the fixed period-17 clock
   from the original comparison.

[The inverse lemma](../../../Rule30/HiddenTileRestartInverse.lean) requires
the actual pairs in the autonomous orbit. A tie supplies those
pairs and yields the next row at T+G. An early or late pulse gives
the ordinary report before T+G. The later data affect the initial
western portion via these inverses, so subsequent records have a
different installation than literal input slots in the first record.

## The last m ticks

The stripe protects the detector until the last m ticks of the
transition. A finite guard on the eastern end of the next row
prevents premature hits during that final interval. The guard
depends only on the chosen record capacity.

| Data bits | First stored bit | Guard in physical site order | m | G |
| ---: | --- | --- | ---: | ---: |
| 2 | 0 | `0000000010000100` | 3771 | 17065 |
| 4 | 0 | `001011111001011011` | 6053 | 27334 |

The first stored bit is a dummy zero, followed by the data and
any necessary zero padding. It covers the entire portion from
site −11 to the launch header. Thus all bits used in the quiet
entry check are independent of both the threshold and the data.
The [two-bit entry](../../../Rule30/HiddenTileRestartEntry.lean) uses this
[forward witness](../../../Rule30/HiddenTileRestartCheck.lean). The
[four-bit entry](../../../Rule30/HiddenTileRestartFour.lean) uses another.
Each witness is a packed row that evolves to the required upper
word while the detector stays silent. [Backwards uniqueness](../../../Rule30/HiddenTileRestartQuiet.lean)
identifies it in the real orbit. [Ready.resume](../../../Rule30/HiddenTileRestartStep.lean)
then composes tests without a false hit between them.

If the next list is empty, m is 8 and the target is the final
alternating stripe. With D the sum of all T+G durations, the finite
patch starts at −22−4D. Its exclusive eastern edge for a first
unrestricted record of length n is 324+1140n. The outward tails
have periods two and 26. The patch and the elapsed comparison
time are linear in stored lengths, thresholds and guard sizes.
The nested inversions take quadratic work in the total duration.

## Replaying complete rows

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_restart 01=1 00=1
python3 -m research hidden_tile_restart 10=1 0110=2 10=1
python3 -m research hidden_tile_restart 0001=1 1001=2 11=1
python3 -m unittest discover -s tests -p 'test_hidden_tile_restart.py'
~~~

Each argument is a binary word followed by its threshold. The
[replay](hidden_tile_restart.py) first constructs the whole seed,
then computes expected observations and samples one unedited
Rule 30 trajectory. It compares the full finite next patch at
each handoff and every detector tick through the full scheduled
duration D, plus 68 ticks by default.

| Input | Handoff ticks | First hit |
| --- | --- | --- |
| `01=1 00=1` | 33929 | 56573 |
| `10=1 0110=2 10=1` | 44198, 100873 | none |
| `0001=1 1001=2 11=1` | 58478, 115153 | 139173 |
