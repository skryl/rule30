# A generated Bobbin digit waits behind unboundedly many highs

Take the five [Bobbin rules](../../forward_loom_bobbin/fifo/README.md).
Set B = 00010 and P = 10000. Use a tape Bʳ P Bˢ with r mod 5
equal to 2 or 4 and r+s a multiple of five. For example, for every
u, v ≥ 0 the following inputs have the same length.

| r | s | New high digit | Eventually empty |
|---:|---:|---:|:---|
| 5u+2 | 5v+3 | 2 | no |
| 5u+4 | 5v+1 | 4 | yes |

Every B consumes one high and writes one zero. The cursor advances
by one. P consumes one high and writes the five bits 10000. Its new
high enters the FIFO **behind s earlier highs** with residue r mod 5.
The remaining B records advance the cursor to zero. After one sweep
the literal tape is r zeros, then P, then s zeros.

The next five high commands are fully determined by the new digit.
In the table a pair gives the write cursor and the remaining residues
in FIFO order. High commands omit runs of low deletions.

| New digit | Start | 1 | 2 | 3 | 4 | 5 |
|---:|---|---|---|---|---|---|
| 2 | (0,2) | (0,1) | (0,2) | (0,1) | (0,2) | (0,1) |
| 4 | (0,4) | (0,23) | (0,31) | (1,1) | (1,3) | (2,ε) |

A residual zero-only tape drains. On the other branch the two-cycle
continues forever in the source. [Source](../../../Rule30/TagRelayApexBobbinDistaffSource.lean)
proves the exact FIFO after every high and the raw exhaustion equivalence.

## One substitution, two fixed exteriors

[Code](../../../Rule30/TagRelayApexBobbinDistaffCode.lean) installs the
same initial phase 3 for every input. Each B maps to the ordinary
Apex spin counts (10,10,10). P maps to (6,4,4). Append five 15s.
This is the complete program. Its construction never queries the
generated digit or executes the source. Selvedge supplies the same
literal 101-bit western period and one-bit zero eastern period for
all lengths. Its final release leaves a quiet stationary sensor.

Three turns of 10 cycle each of three sets of five phases. Columns
are the current write cursor.

| Stage | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Before P | 3 | 14 | 2 | 13 | 11 |
| Waiting with 2 | 1 | 10 | 12 | 6 | 7 |
| Waiting with 4 | 9 | 4 | 8 | 15 | 0 |

The [readout](../../../Rule30/TagRelayApexBobbinDistaffRead.lean) measures
one received message bit at site 151 and tick 52656r + 16852. One
means 2 and zero means 4. Toggle that site once. The same two following
turns of 4 route to the opposite row of the table **at the very same
cursor**, preserving the entire western continuation. At ticks
52656r + 51280 + 52656k for k = 0 through s, the three raw sites
0, 11 and 16 recover the stored digit. It is 4 iff site 0 is high or
sites 11 and 16 agree. Both the untouched and the edited orbit then
use the same five turns of 15. Five taps recover the small residual
FIFO at every such boundary.

[The source proof](../../../Rule30/TagRelayApexBobbinDistaffSource.lean) describes the
ordinary binary tape immediately after each high. During input processing the decoder uses the scheduled number
of pending B records. The mutable cursor and the new digit come from
the row. This dependency disappears when the original highs are gone.

## An all-times test on both orbits

[Alarm](../../../Rule30/TagRelayApexBobbinDistaffAlarm.lean) uses one fixed
horizontal pattern on −8234 through 28. Its only possible hit is at

    T = 52656(r+s) + 141190.

The unedited orbit hits iff the raw source eventually empties. The
single edit reverses the result. A second test reads 21 sites in time
on the one column −884 and starts at T + 2109 on exactly the same
branch. Both checks quantify over all nonnegative ticks, including
the edit, release and infinite aftermath.

For (r,s) = (2,3) and (4,1), complete physical replays found T = 404470.
The sampled columns at −884 agree up to a single difference at 406585
in each paired run through release and another 202 ticks. The replay
checks the full received message before the toggle, every returned
phase word, the rolling column detector and the release. The horizontal
pattern assertion is proved in Lean.

This family uses arbitrarily many preallocated record commands, one
generated digit and five terminal high commands. The quiet release
represents non-exhaustion on the continuing branch. It does not
continue simulating that branch physically forever. The result leaves
an unbounded live queue and general five-rule control open.

```sh
lake build Rule30.TagRelayApexBobbinDistaffAlarm
python3 -m research tag_relay_apex_bobbin_distaff 14 11
python3 -m research tag_relay_apex_bobbin_distaff 2 3 --full
DISTAFF_FULL=1 python3 -m unittest discover -s tests -p test_tag_relay_apex_bobbin_distaff.py
```

Use the compiled preload and orbit backends for the full physical tests.
Without the flag the tests compare high-by-high binary commands to the
phase recurrence.
