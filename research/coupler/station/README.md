# A single generated bit at the next Canal station

Start with phase 11 of the Canal clock through site 0. Use the low bit
of each hexadecimal word at site 1. Site numbers below are offsets, so
the entire construction can be translated.

## Autonomous pair

Write `0xb990e272fe45c9163e6e22f16`, then zeros. For the second input,
set site 88 high. Both rows begin with sites 1 through 40 exactly equal
to the natural continuation of the clock. Here is their subsequent
[autonomous evolution](../../../Rule30/CouplerStationReturn.lean).

| Site 88 at 0 | Sites 1–40 at 182 | Site 41 at 182 | First `01` at sites 0,1 |
|---|---|---|---|
| 0 | `0x6049b8ff16` | 0 | 286 |
| 1 | `0x6049b8ff16` | 1 | Never |

A decision reaches the station 47 sites west of the changed bit after
fourteen clock periods. Changing **only** site 41 at that time reverses
the eventual outcome in either direction. Those two edits test
causality on separate copies. Neither edit occurs on the ordinary pair.

## Reusable condition

[The contact theorem](../../../Rule30/CouplerStationInput.lean) applies whenever
a row has the phase-11 western clock and the indicated forty cells.
A low site 41 gives the first report 104 ticks later. A high site 41
locks the station within 74 ticks and keeps all western stations silent.
Everything east of site 41 is free. The [projection](../../../Rule30/CouplerStation.lean)
and [transition tables](../../../Rule30/CouplerStationTable.lean) check each step
for both possible values of the next unknown bit.

Two [vertical alarms](../../../Rule30/CouplerStationAlarm.lean) follow if the clock
initially held and the station stayed quiet up to this contact. On low
input at time t, the first vertical `000` at site 0 ends at t+105 and
the first `00` at site −7 ends at t+118. High input excludes both forever.

The prepared pair establishes a finite delay. An interface to arbitrary
cyclic tag programs still needs to produce the common forty cells
at the right time while keeping every earlier tick quiet. This result
establishes the local report at site 0. It gives no transmission claim
for a station farther west on the send branch.

## Why the natural three-input medium needs a guard

Keep the phase-11 medium through site 41, optionally flipping any subset
of sites 24, 30 and 41. Two common tails force opposite behavior for
**all eight** settings. Write one of the following words starting at
site 42 and use zeros beyond it.

* `0x3d9` makes every setting lock by tick 301.
* `0x807` makes every setting report between ticks 143 and 247.

[These counterexamples](../../../Rule30/CouplerStationGuard.lean) exclude trimming
the natural three-input experiment to 41 cells and leaving an arbitrary
eastern continuation. They permit operation with its prescribed continuation.

Run `python3 -m research coupler_station` to replay the contact pair and edits,
or add `--table` for the finite certificates. [Tests](../../../tests/python/coupler/test_coupler_station.py)
compare the certificates to Lean and independently replay the ordinary
rows and counterexamples with the Python and automatic backends.
