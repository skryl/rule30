# A stationary 22-tick clock hears three generated heads

Watch site 6 at every tick from initialization. The six-bit vertical
word **101001** occurs exactly when the [Repeat](../../flare/repeat/README.md)
program halts, on its two ordinary one-bit inputs. The observer gets
no phase, address, expected date or input length. A single changed
cell at any one of the first three regenerated heads on the live row
also breaks the clock. This construction uses no scheduled aperture
and no western inverse strip.

| Ordinary input | Program behavior | Reading at site 6 |
|---|---|---|
| 0 | Drains after one command at tick 3 | First 101001 ends at tick 68 |
| 1 | Regenerates a one on every command forever | Repeats 0000000000100101010101 forever |

## Fixed initial row

Use [Flare](../../compass_queue/flare/README.md) bit `135+i` for negative sites i.
Write `010110` at 0 through 5. At 6 through 37 write the low bit
first of `0x8e05ec4c` for input one, `0x9e05ec4c` for input zero.
All higher sites are blank. Only **site 34** changes.

The sole appendant is `1`. [The source](../../../Rule30/TideWatchSource.lean)
is the ordinary Binary Queue with a literal program bit at site 37.
On the live input command k is read at tick `9(2^k−1)`. The moving
parser and its transition times describe the source computation.
The stationary halt test reads only site 6.

## Which later instructions can matter?

On a separate copy of the live orbit, invert just one generated high.

| Command | Tick | Site | First 101001 ends |
|---|---:|---:|---:|
| 1 | 9 | 42 | 134 |
| 2 | 27 | 58 | 310 |
| 3 | 63 | 93 | 420 |

[The causal proof](../../../Rule30/TideWatchAlarm.lean) shows that each raw
high is the result of an actual append. Each single change eliminates
every high-head parse at that instant and causes the report. A
changed row need not encode a valid alternative source state.
The tests are external interventions, never part of normal operation.

[All sixteen combinations](../../../Rule30/TideWatchOutcomes.lean) of initial
data and the three diagnostic flip flags are verified. When several
flips are enabled they occur at the **ordinary** coordinates. On
input one, the first enabled flip determines the date in the table
even with all subsequent flips. On zero the date stays 68. The first
reported word always ends exactly at the first deviation from the
22-tick oscillator.

## Why this receiver eventually stops listening to the moving head

[The invariant](../../../Rule30/TideWatchFilter.lean) uses 1,569 phase and
word pairs on sites 6 through 41. Every step admits either eastern
neighbor. The live trajectory has reached this region by tick 374.
After that, arbitrary single-cell toggles at sites 42 or farther
east cannot break the clock. Commands 4 and 5 occur earlier, at
ticks 135 and 279. Both are checked directly.

[The cutoff theorem](../../../Rule30/TideWatchLimit.lean) covers any subset,
even infinite, of the original head coordinates from command 4 on.
The entire site-6 trace stays unchanged. The calculation therefore
gives three distinct later opportunities on one installation, with
a proved limit. A continuing physical connection to arbitrarily late
generated commands remains open.

```sh
make orbit_fast
python -m research tide_watch
python -m unittest discover -s tests -p test_tide_watch.py
lake build Rule30.TideWatchLimit
```

The replay locates moving taps directly from the source and checks
the ordinary and diagnostic traces through tick 640. The tests also
regenerate the 36-cell invariant and its transitions. Lean proves
both the eternal silence and the exact first reports.
