# A six-cell alarm after exhaustion on a four-input eight-rule system

The same observation of Rule 30 recovers every generation of one small
cyclic tag program, starting with the initial tape. All four inputs
use the [same eight appendants](../spool/README.md), the same two
periodic exteriors, the same schedule and the same alarm. Only two
literal input sites change.

The [combined theorem](../../../Rule30/TrackBeaconLaunchRun.lean)
proves tape and cursor agreement at **every generation boundary**.
It also proves that the six-cell alarm fires if and only if the tag
source halts, and only after the readout has shown the empty tape.
The alarm needs no date or tape reader. The tape correspondence uses
a scheduled projection. The four inputs have a simple AND criterion
and the growing branch repeats one pair. **Universality remains open.**

## What happens on the first two passes

Call the input bits a and b. The initial tape is `0000ab000000` at
phase 0. A pass consumes exactly the tape present at its start. The
new bits wait until the next pass.

* A high a appends a 12-bit record. A high b appends a 36-bit record.
  The first pass ends at phase 4.
* If present, the first record moves the cursor by four places modulo
  eight, without producing a high on the outgoing tape. Only if that
  record is present does the second record run in its productive phase.
  The two together generate four X symbols, `0101`, on a 32-bit tape.
* Each subsequent two-pass round doubles the number of `01` pairs.
  An empty tape simply stays empty.

[Source proof](../../../Rule30/TrackBeaconLaunch.lean) ·
[Initial records](../../../Rule30/TrackBeaconLaunchFirst.lean) ·
[All-tick alarm](../../../Rule30/TrackBeaconLaunchAlarm.lean)

| Input ab | Length at tick 7 | Length at tick 37 | Phase at 37 | First 001001 |
| --- | ---: | ---: | ---: | ---: |
| 00 | 0 | 0 | 4 | 91 |
| 01 | 36 | 0 | 0 | 49 |
| 10 | 12 | 0 | 0 | 69 |
| 11 | 48 | 32 | 4 | never |
| 11 with one diagnostic deletion at tick 7 | 36 | 0 | 0 | 81 |

This is a different source encoding from the
[earlier heartbeat](../beacon_growth/README.md). That example retains
its early mismatch on input 10.

## Which cells matter

From site zero westward repeat `1011111`. To the east put highs
at sites 1 and 6, put a at 5 and b at 9, and leave the rest blank.
Watch `001001` in increasing order at sites −1 through 4 throughout
the run. Input 11 enters a certified set of western prefixes at tick 6.
Site zero then continues its `1110` heartbeat forever.

At tick 7 the first record has its high at site 6. The other record
uses sites 8, 14, 15 and 16. At tick 37 the four possible X highs are
at sites 13, 17, 22 and 35. Each padding zero has a distinct physical
site. The [constructor](../../../Rule30/TrackBeaconLaunchField.lean)
installs no computed output bit.

On a separate copy of 11, clear just site 6 at tick 7. The next X
tape vanishes and the stationary alarm fires at tick 81. **Every**
decoded state from tick 7 on now agrees with the ordinary 01 branch.
The two alarm dates differ. Equal projected tapes need not imply
identical surrounding material. This experiment establishes sensitivity
to an intermediate data cell. It does not establish a general
empty-queue detector or prove that the alarm receives its input from
the four X sites at tick 37.

## What the later observer supplies

For N pairs, reserve an ordered slot for every bit. Read X at
`2^(96+1344N) − 4` and Y at `2^(96+2688N) − 5`, except for the first
X at tick 37. Y and the next X are one tick apart. At date t, ray i
means site `13 + t − i`. Ray 58 is an occupancy bit. Ray 14 for Y
or 19 for X supplies the cursor. All data slots on the stopped inputs
are low, including in the diagnostic run.

The [prefix calculation](../../../Rule30/TrackBeaconLaunchRays.lean)
uses the triangular forward rule to jump to these enormous dates
exactly. The [layout](../../../Rule30/TrackBeaconLaunchTape.lean)
places different logical bits on distinct sites. The observer still
provides the slot count. The repeating region has no proved physical
end marker for that count. These statements cover passes, not every
individual pop.

## Reproduce

```sh
lake build Rule30.TrackBeaconLaunchRun
python3 -m research track_beacon_launch 11
python3 -m research track_beacon_launch 11 --cut
python3 -m research track_beacon_launch 10
python3 -m unittest tests.python.track.test_track_beacon_launch
```

The [replay](track_beacon_launch.py) evolves ordinary cones through
the first alarm, computes later ray samples by exact prefix recurrence
and compares them with a separate tag interpreter. The finite replay
alone cannot establish silence forever.
