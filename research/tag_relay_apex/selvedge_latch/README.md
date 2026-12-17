# Reading and rewriting one Apex storage cell

The same site **217** carries the current bit every 17,982 ticks.
Starting in phase 14 stores zero and phase 15 stores one. Install any
number n of fifteen-spin returns, then one query and the
[Selvedge](../selvedge/README.md) final reader. The western program
depends only on n and the query bit. Both tails are fixed.

| Tick within one storage round | Rule 30 event |
|---:|---|
| 0 | Phase 14 or 15 at site 0 |
| 17,482 | 38-bit message beginning at 214 |
| 17,486 | Site 217 equals the stored bit |
| 17,742 | Receiver phase 15 for zero or 0 for one at site 105 |
| 17,982 | The stored phase returns to site 0 |

Setting **just that cell** at tick 17,486 selects the corresponding
phase at 17,982, regardless of the previous bit. The following western
controls remain intact. A subsequent visit reads the new value.
Without interventions the bit persists for the whole storage interval.
The changes are diagnostic interventions. There is no autonomous writer
here.

[Check](../../../Rule30/TagRelayApexSelvedgeLatchCheck.lean) and
[Latch](../../../Rule30/TagRelayApexSelvedgeLatch.lean) verify all four cases.
Four ticks after arrival the receiver knows a 399-site interval starting
at −151. The four paths agree on its western boundary through 256 further
ticks, even with arbitrary eastern data. The following fifteen spins
finish the return. [Run](../../../Rule30/TagRelayApexSelvedgeLatchRun.lean)
allows any sequence of keep, toggle, clear and set operations at this
same site. Repeated keep is the unedited Rule 30 orbit.

## Exact query

A query for zero uses six spins and a query for one uses five.
[Observe](../../../Rule30/TagRelayApexSelvedgeLatchObserve.lean) proves that
the long [Beacon](../beacon/README.md) test at **site −884**, dense
or sparse, matches exactly once if the final bit equals the query and
never otherwise. The start time of that match is

```
17,982 n + (17,208 if querying zero or 17,122 if querying one) + 2,109.
```

The test slides at every tick. It needs 5,241 ticks beyond each candidate
start. The entire raw column for two histories with the same program
agrees when their final bits coincide. Otherwise the sole disagreement is
six ticks after the indicated start, even if their bits differed through
every previous round.

For example, keeping zero and then toggling it suppresses the unedited
zero-query match at 55,281. Toggling twice instead leaves the raw column
unchanged.

```sh
lake build Rule30.TagRelayApexSelvedgeLatchObserve
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_selvedge_latch.py'
python3 -m research tag_relay_apex_selvedge_latch 0 0 '.!'
```
