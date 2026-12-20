# One generated cell starts a stationary controller

The [first three-bit increment](METER_OVERFLOW.md) can set a
[stationary register](TOGGLE.md). The register can then run an arbitrary
stream of operations and report the result of **each** READ at a fixed
location. In the setting that repeats READ forever, a true result starts
a permanent rhythm and a false result gives silence at every tick.

The three-bit source also continues to increment every 98,304 ticks.
Only the three initial register sites change across its eight inputs.
The two machines are coupled on the first increment. A later increment
does not overwrite the stationary register.

## Watch a run

From the repository root with `orbit_fast` and `hidden_tile_pin` built,
run the finite four-READ demonstration.

```sh
python -m research.general.lamp_stop.meter_overflow_station 7 --script RRRR --reuse
```

| Tick | Site | Observed event |
|---:|---|---|
| 0 | 8, 10, 12 | Input 111 |
| 5 | 13, 15, 17 | Increment result 000 |
| 29 | 7 | Overflow cell is high |
| 126 | −19 | First stationary register bit is high |
| 222, 510, 798, 1,086 | −36 to −9 | All four tests fire |
| 98,304 and 98,309 | Moving register | The next increment takes 000 to 001 |

Change 7 to 6 and the tests are all silent. Add `--mode high` to test
the high result bit instead, one tick later. Add `--invert` to complement
the chosen condition. In the same program, `H` holds, `F` flips, and
`0` or `1` writes a constant. Each command takes 288 ticks. A READ of a
high bit gives one report at age 96 and leaves the bit high. No other
case reports.

The finite program is followed by permanent silence. An infinite
version with four READs followed by more READs shares the same rule
at each instruction. Lean proves that, for READ repeated forever, the
only possible hits are at ticks `222 + 288n` in overflow mode and
`223 + 288n` in high mode. Either **every** such tick fires or none
does. The initial exteriors are eventually periodic for an eventually
periodic program. Their western period need not be short.

## How the input works

Any mechanism able to set site 7 and prepare the western continuation
can use this register. It has no requirements on the cells east of 7.
At contact, sites −120 through 6 always have the same 127 bits, even
when the program changes. In hexadecimal, least significant bit at
the west, those bits are `0x901912a96fe32f589da113fdbc8a6e0`.
The variable cell at 7 makes the first 16-site word either `0x0901`
or `0x8901`.

| Age after contact | Occupied sites | Incoming zero | Incoming one |
|---:|---|---|---|
| 0 | −8 to 7 | 0x0901 | 0x8901 |
| 13 | −11 to 4 | 0xc583 | 0x5303 |
| 25 | −23 to 0 | 0xf1aaa0 | 0xe35ea0 |
| 49 | −23 to 0 | 0x8d4db1 | 0xb83f59 |
| 73 | −23 to 0 | 0x9faaaa | 0x54c8d4 |
| 97 | −23 to 0 | 0xd950cf | 0xc15557 |

The two possible words at age 25 give exactly the boundary histories
of the first stage of a HOLD. That is why the last three stages work.
For the earlier stages, both branches have the same western input
when the desired later words are evolved backwards. The compiler uses
the zero branch throughout. The actual branch becomes known during
the forward evolution. The detector is silent throughout this transfer.

To supply an isolated input directly, run
`python -m research.general.lamp_stop.borrow_toggle_contact RFR0R1R 1`.
In Python, `borrow_toggle_contact.launch(script).data` contains
every required site below 7 in increasing site order. Its first site
is −411 minus 1,152 times the program length. Farther west the even
sites are high and the odd sites low.

## Use the value as a borrow

```sh
python -m research.general.lamp_stop.meter_overflow_station 7 --subtract 3 5 5
python -m research.general.lamp_stop.meter_overflow_station 7 --subtract 3 5 5 --flip-control 6
```

The first program computes 5 − 5 − 1 in three bits. At site −19 the
three result digits are all ones. At site −10 each generated digit
reappears 142 ticks later. Each copy is consumed as a control. The
last borrow gives one detector hit at tick 3,678.

The second program is a diagnostic intervention. It toggles the
middle of those three control cells at tick 1,996. The station now
returns a low final borrow and the detector stays silent. On **any**
two equal unsigned words of **any** width the same intervention on
**any** one of these copies can select the final outcome.

Two separate interventions isolate the earlier stages. `--flip-high`
changes the increment's high result at tick 5 and affects both
registers. `--flip-contact` changes just site 7 at arrival, redirecting
the stationary register. Ordinary execution uses neither intervention.

## Proof map

* [ContactCheck](../../../Rule30/LampStopBorrowToggleContactCheck.lean)
  and [ContactStart](../../../Rule30/LampStopBorrowToggleContactStart.lean)
  verify the common input and transfer into the stationary register.
* [ContactPatch](../../../Rule30/LampStopBorrowToggleContactPatch.lean)
  and [ContactQuiet](../../../Rule30/LampStopBorrowToggleContactQuiet.lean)
  prove the fixed strip and prelaunch silence.
* [ContactRun](../../../Rule30/LampStopBorrowToggleContactRun.lean)
  proves command execution and exact reports on finite and infinite
  programs. [ContactPeriod](../../../Rule30/LampStopBorrowToggleContactPeriod.lean)
  proves periodic preparation and the repeating READ case.
* [ContactArithmetic](../../../Rule30/LampStopBorrowToggleContactArithmetic.lean)
  proves raw operand, output, control and intervention laws.
* [OverflowStation](../../../Rule30/LampStopMeterOverflowStation.lean)
  and [OverflowPersistent](../../../Rule30/LampStopMeterOverflowPersistent.lean)
  connect these results to the live three-bit register. The trigger,
  stationary updates and all-time detector are on one orbit.

This is a physical persistent signal from a known first operation.
Later commands can use its value indefinitely. The construction does
not yet supply an unscheduled halt from a universal computation.
