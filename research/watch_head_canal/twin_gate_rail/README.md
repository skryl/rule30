# Two samples of one returning signal

The same cell at **site 430** reads early, late or absent on every
[Twin Gate Line](../twin_gate_line/README.md) installation
described below. The packet can reach that point arbitrarily late.
The stationary alarm at **−3** only watches for 1001, every tick
from the initial row. It does not consult these two samples.

For distance index n ≥ 0 let T = 2063 + 1677n. The two readings are
13 ticks apart. The source is at D = 984 + 533n.

| Input | First empty at source | Site 430 at T, T+13 | First 1001 at −3 |
| --- | --- | --- | --- |
| 00 or 11 | 71 | 10 | T+1377 |
| 10 | 84 | 01 | T+1390 |
| 01 | Never | 00 | Never |

## Two ways to test the result

On any terminating input, flip just the first sample **or** just
the second sample. Either flip keeps site −3 on its original
13-tick rhythm forever. Even adding a high to the other slot can
block a valid return. The proof permits an intermediate station
to register a damaged packet before the next one arrests it.

On input 01 the same first or second edit gives the ordinary early
or late date respectively. More generally, on the one unmodified
silent installation the cell remains low at every tick t with
t mod 13 = 9. Choose any such tick for a separate diagnostic copy
and flip that bit high. The first 1001 ends at **t+1377**. For
example, with n = 0 and t = 3506 this gives 4883.

The unedited runs have no external control. The arbitrary delay
in the last test comes from the time of an external edit. Increasing
the distance delays a natural arrival but does not extend the source
computation. The task of selecting an unbounded release time from a
running general queue remains open.

## What carries the timing

Use the [same source](../twin_gate_line/README.md) with its
distance parameter set to n+1. Extend its eastern zero padding from
D+540 through D+773. This gives a 937-cell patch at all distances.
Everything farther east is free. By tick 852 or 865, respectively,
a positive input has produced the low-bit-first word

```text
0x5D966F26A341940ADB
```

in the 72 sites immediately east of D−164. The low 16 bits are the
standard 0x0ADB packet. All 72 bits recur after 129 ticks and 41
sites of westward motion, whatever the higher cells contain. This
stronger invariant also controls the response to a single edit.

At a station b carrying that word on tick s, site b−21 reads 0, 1,
0 at ticks s+37, s+50 and s+63. With b = 451, the early source uses
the last two readings for the table above. The late source uses
the first two. Site 430 is 21 positions west of 451 in both cases.

## Verification

[Carry](../../../Rule30/WatchHeadCanalTwinGateRail.lean) proves the invariant,
[Source](../../../Rule30/WatchHeadCanalTwinGateRailSource.lean) establishes it
on the raw orbit and [Pair](../../../Rule30/WatchHeadCanalTwinGateRailPair.lean)
identifies both samples at every crossing.
[Flip](../../../Rule30/WatchHeadCanalTwinGateRailFlip.lean) proves the three
arrests and the launch from a quiet medium.
[Result](../../../Rule30/WatchHeadCanalTwinGateRailResult.lean) joins these
with the source computation and the all-time alarm.

```sh
make orbit_fast
python -m research watch_head_canal_twin_gate_rail
python -m research watch_head_canal_twin_gate_rail --flip 1
python -m research watch_head_canal_twin_gate_rail 01 --flip 111
python -m research watch_head_canal_twin_gate_rail --lean | cmp - Rule30/WatchHeadCanalTwinGateRailTable.lean
python -m research watch_head_canal_twin_gate_rail --ports | cmp - Rule30/WatchHeadCanalTwinGateRailPorts.lean
python -m unittest discover -s tests -p test_watch_head_canal_twin_gate_rail.py
lake build Rule30.WatchHeadCanalTwinGateRailResult
```
