# Two generated operands return on one stationary column

The table is **(1, 0)**, starting with instruction zero. Load four
letters `a,!a,b,!b`, where a and b are independent bits. Exactly one
of the first two commands writes a letter, and exactly one of the next
two does. By command 4 the original input has gone. The tape consists
of two newly written letters, **a,b**. They reach the moving head on
commands 4 and 5.

Read just **site 2** on the ordinary Rule 30 orbit. Find the first
two consecutive lows. From the second low wait 1,298 ticks to read a,
then another 1,476 ticks to read b. Neither the command dates nor the
moving positions enter this observer.

| Initial tape | Command 4 tick, site | Command 5 tick, site | Two raw contacts | Returned bits |
|---|---|---|---|---|
| 0101 | 121, 146 | 169, 192 | 01 | 00 |
| 0110 | 193, 219 | 241, 266 | 00 | 01 |
| 1001 | 155, 183 | 427, 454 | 11 | 10 |
| 1010 | 227, 255 | 499, 526 | 10 | 11 |

## One installation

Use the period-143 [Flare](../../compass_queue/flare/README.md) background
`bit(38+j)` at every site j below 9. Install the following 31 bits
in increasing site order starting with the low bit at site 9, then
continue with zeroes.

```
0x46ea27a8 XOR (a * 0xc000000) XOR (b * 0x1800000)
```

Only four initial cells vary. At sites 36, 35, 33, 32, respectively,
the four bits are literally a, !a, b, !b. These are the first four
Binary Queue taps. Sites 39, 40 hold the program. The encoding formula
does no source simulation.

The first double zero on site 2 is always at ticks 27 and 28. This
also triggers the [four-site Flash test](../post_flash/README.md)
at tick 28. The start signal carries no input information and precedes
both operand reads. Even after this activation, the same raw site 2
responds independently to both later moving contacts.

## Causal check

For each input choose two independent intervention flags e and f.
On command 4 toggle the displayed site if e is set. On command 5
toggle the second displayed site if f is set. Always use the ordinary
run's designated coordinates. Evolve by Rule 30 everywhere else.
These diagnostic runs need not be legal alternate queue executions.

On all sixteen movies the first physical bit after intervention
is `a XOR e`. The second is `(!b) XOR f`, regardless of e. The
stationary column returns exactly

```
tick 1326     a XOR e
tick 2802     b XOR f
```

Thus either contact can reverse its own output with no effect on the
other returned bit. The proof covers both edits in the same experiment.
The unedited row is the actual orbit at every tick.

## Evidence and scope

The [loader](../../../Rule30/DoubleRelayBobbinTrackPostFlashData.lean) proves
literal input taps and the common synchronization point. The
[source](../../../Rule30/DoubleRelayBobbinTrackPostFlashDataSource.lean) proves
the Queue states, unique physical durations and the reread parses.
[View](../../../Rule30/DoubleRelayBobbinTrackPostFlashDataView.lean) and
[Wire](../../../Rule30/DoubleRelayBobbinTrackPostFlashDataWire.lean) connect the
physical sites to exact bit-parallel evolution. The [finite table](../../../Rule30/DoubleRelayBobbinTrackPostFlashDataTable.lean)
checks every input and edit in the kernel. The [return theorem](../../../Rule30/DoubleRelayBobbinTrackPostFlashDataRun.lean)
identifies the outputs on the synchronized column.

The fixed header, common support and two delays were found by finite
search across the intervention truth tables. In particular the 00 marker
occurs at one common known time on these inputs. The observer still
counts two finite waits. There is no proof here of unbounded delivery,
a next-packet delimiter, or selection of an arbitrarily late halt.
The output dependencies do not identify a unique physical path.

```sh
python3 -m research double_relay_bobbin_track_post_flash_data
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_flash_data.py
```

For this patch the script checks all sixteen physical movies and scans
all ticks 500 through 2,802. The only common delays implementing the
two requested truth tables in that interval are 1,298 and 2,774,
both measured from the second low.
