# Read a whole queue at the current contact

[Cadence Plane](../../quick_stop/cadence_plane/README.md) has one fixed
support for sixteen independently loaded four-bit tapes. Its cyclic tag
table is `(ε, 01)`. A new decoder reads **the entire tape, phase,
head, write enable and empty condition from one row** at each contact.
It takes eleven fixed bits. It needs no future samples, command number,
initial tape or reading of the alarm. The earlier four-column decoder
looked forward through as many as six later contacts.

The decoder is still an external description of the trajectory.
It starts at tick 3, then chooses waits of 27 or 17 ticks. The
[direct latch detector](FLASH.md) works on every tick. The physical
oscillator at site 3 independently issues the five-sample word `11101` at tick 120 on four inputs
and remains in phase forever on the other twelve. Check every tick.

## The ordinary command

Call the current row y. Sample sites 21, 22, 23, 27, 28, 30, 31,
32, 84, 86 and 95. The local mode at sites 21 through 23 suffices
to select the operation.

| Condition | Meaning | Raw head | Append on one | Next contact |
|---|---|---|---|---|
| 21 and 22 low | Empty | — | — | Stop |
| 21 high and either 22 or 23 high | Odd | 30 | 01 | In 17 ticks |
| Otherwise | Even | 31 AND 84 | ε | In 27 ticks |

A nonempty command deletes its head. [The decoder](instant.py) also
recovers the remaining symbols directly. On the first contact it
reads 84, the complement of 27, 86 and 32. On the first odd contact
it reads 30, 95 and 31. The other states need a shorter reading,
possibly followed by an extra `01` pair. In both recurrent classes
the entire tape is either `01` or `1` followed by an additional
`01` exactly when site 27 is high.

The phase and tape claims hold at contacts, including every contact
in an infinite run. They do not classify arbitrary intervening ticks.
The largest tape on these runs is four symbols.

## Why the empty bit matters physically

Let the initial tape be abcd. The two possible writes are selected
at ticks 30 and 74. At tick 91 all four original symbols have been
deleted. The unmodified row has the following values.

| b | d | Decoded tape | Site 21 | Site 22 | Site 3 on tick 120 |
|---|---|---|---|---|---|
| 0 | 0 | ε | 0 | 0 | 1 |
| 0 | 1 | 01 | 0 | 1 | 0 |
| 1 | 0 | 01 | 0 | 1 | 0 |
| 1 | 1 | 0101 | 0 | 1 | 0 |

Site 22 is the actual [NAND latch](STATION.md) on trial 8. Every
ordinary nonempty result can be changed to a unique report at 120
by lowering only site 22 at tick 91 on a comparison copy. Raising
the terminal low instead keeps the rhythm through tick 130. That
last change need not silence the alarm forever.

## Change a write decision and restore the alarm

Start with `1010`. The first odd head is zero. In a separate run,
invert only the head at site 30 on tick 30 so it appends `01`.
These are all readings of the very same decoder on the current row.

| Tick | Ordinary | Head changed at 30 |
|---:|---|---|
| 3 | 1010 | 1010 |
| 30 | 010 | 110 |
| 47 | 10 | 1001 |
| 74 | 0 | 001 |
| 91 | ε | 01 |
| 118 | — | 1 |
| 135 | — | 01 |

The change preserves the two older trailing bits and adds a generated
pair behind them. The pair keeps circulating and site 3 stays quiet
forever. At tick 91 site 22 is now high. **Restoring only that cell
to its original low at this tick recovers the unique original alarm
at 120.** Every later 45-sample window has an eleven-tick mismatch.
These tests cover all four choices `a0c0`.

The second intervention is a test of the alarm path. No tape
correspondence is claimed after forcing that result. Neither
intervention is needed on ordinary runs. The fixed short inputs and
the repeated pair remain restrictions on computation.

## Checks

* [Instant](../../../Rule30/LampStopStationInstant.lean) defines the
  eleven readings and checks the finite contacts on all sixteen rows.
* [InstantLoop](../../../Rule30/LampStopStationInstantLoop.lean)
  proves the whole tape and the update at every reachable contact.
* [InstantEdit](../../../Rule30/LampStopStationInstantEdit.lean)
  checks the same decoder throughout the edited histories.
* [InstantGate](../../../Rule30/LampStopStationInstantGate.lean)
  connects storage to the physical latch, tests each possible latch
  output and proves the complete two-change alarm history.

```sh
make orbit_fast
python3 -m research.general.lamp_stop.instant --word 1010
python3 -m unittest tests.python.general.test_lamp_stop_instant
lake build Rule30.LampStopStationInstantGate
```
