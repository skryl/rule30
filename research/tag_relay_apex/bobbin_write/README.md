# A changed write reaches the same Bobbin register again

One site outside the decoder changes a generated pair. One visit
later, a second site inside the decoder can restore that pair.
The next head and subsequent write decide whether the ordinary
empty signal ever appears. All eight comparisons below use the
[same stationary command](../bobbin/README.md).

## A sender and a stored third digit

Run Bobbin on `00001`. At tick 17,132 all five decoding taps read
a single residue 4 with write position zero. Site 186 is high.
Clearing just that site leaves the decoded FIFO unchanged.
The next visit actually contains 22 in place of the ordinary 23.
Site 179, the rear-slot flag on the pair, changes from low to high.

Alternatively start with `00010001000010`. It has write position
four and FIFO 322. At tick 17,132 toggling site 179 changes
the last digit to 3, leaving both earlier digits fixed. The first
pop removes the leading 3 and advances the write position to zero.
The next visit contains 23 in place of 22. This time the changed
bit returns to the very same site with opposite polarity.

In either experiment the second optional toggle is at tick 34,684
and site 179. It interchanges 22 and 23 with the front still
occupied by 2. At tick 52,236 site 201 tests the new head in 21 or
31. One visit later 21 has become 11 at q = 0, while 31 has become
a single 1 at q = 1. Only the latter branch drains.

| Starting FIFO | First toggle | Second toggle | FIFO arriving on visit 1 | FIFO on visit 2 | First detector start |
| --- | --- | --- | --- | --- | --- |
| 4 | no | no | 23 | 31 | 89,869 |
| 4 | no | yes | 23 | 21 | never |
| 4 | yes | no | 22 | 21 | never |
| 4 | yes | yes | 22 | 31 | 89,869 |
| 322 | no | no | 22 | 21 | never |
| 322 | no | yes | 22 | 31 | 89,869 |
| 322 | yes | no | 23 | 31 | 89,869 |
| 322 | yes | yes | 23 | 21 | never |

[WriteCheck](../../../Rule30/TagRelayApexBobbinWriteCheck.lean) proves
the two additional 260-tick landing certificates. Both preserve
the shared western edge history for arbitrary eastern data.
[Write](../../../Rule30/TagRelayApexBobbinWrite.lean) proves the physical
sequence in `cascade` and the unchanged sender code in `print`.
[WriteAlarm](../../../Rule30/TagRelayApexBobbinWriteAlarm.lean) proves
`restored` and `third` at every candidate start on column −884,
including windows that cross either intervention. Starts recur
every 17,552 ticks after the first. `ordinary` identifies the
untouched comparison with a single autonomous Rule 30 trajectory.

The parity relation is between optional diagnostic cell changes
at two dates. It gives a causal test of a generated write. It
does not provide an autonomous two-input parity gate.

## All five head residues

[Wide](../../../Rule30/TagRelayApexBobbinWide.lean) reads fifteen states
on the same command. The taps at 179, 181, 203, 208 and 210 have
weights 1, 2, 4, 8 and 16. The extra five states join the original
closed dictionary in at most two visits.

| Phase | Tap code | q | FIFO | Next phase |
| --- | --- | --- | --- | --- |
| 2 | 29 | 4 | 323 | 11 |
| 9 | 1 | 1 | 0 | 6 |
| 10 | 8 | 0 | 30 | 9 |
| 13 | 31 | 4 | 321 | 0 |
| 15 | 28 | 4 | 322 | 1 |

In particular the single residue 0 really writes at q = 1.
`Wide.source_read` and `Wide.exhaustion` relate all fifteen
initial states to the unmodified binary source. The largest
supported queue contains three high positions. The remaining
limitation is bounded storage.

## Replay

```sh
lake build Rule30.TagRelayApexBobbinWriteAlarm
python3 -m research tag_relay_apex_bobbin_write --all
python3 -m unittest discover -s tests -p test_tag_relay_apex_bobbin_write.py
```

The replay selects every diagnostic site before evolving the row.
It records before and after messages, checks all phase returns and
the remaining western word, and scans the raw column at every tick.
