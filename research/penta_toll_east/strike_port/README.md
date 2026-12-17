# A physical eastern pickup reaches the B75 Strike alarm

[StrikePort.unedited](../../../Rule30/PentaTollEastStrikePortInstall.lean)
connects one [eastern admission](../duet/README.md) to the
[Strike](../../forward_loom/b75_strike/README.md) alarm on a single ordinary
Rule 30 orbit. There are **no edits** during execution. A single
finite eastern word varies over one common periodic western background
and a blank right tail.

| Tick | Physical observation |
|---:|---|
| 69,108 | Site 168 supplies a bit b. |
| 69,537 | The Toll packet at sites 0 through 7 has site 5 equal to b. The Strike turn starts here. |
| 69,556 | Site −8, the ordinary Strike admission location, equals b. |
| 70,515 | The 4,580-cell Strike alarm at sites −4,976 through −397 fires iff b is high. |
| 71,001 | A high input causes a missing high at site −881. |
| 593,825 | The original B75 western stock has returned in slot 1 in both cases. |

Lean proves that every tick from 69,537 onward is free of the spatial
alarm except the indicated tick in the high case. Earlier startup is
checked separately in the two example runs. No property of the eastern
input or of its later evolution is needed to prove the transfer law.

## The changed command pair

The first two commands of the first Strike turn are 89832 and 13682.
These replace 327684 and 316331. The five following spins and the
remaining thirty-four launches stay unchanged. The new pair accepts
all four possible returned Toll packets. It forms the pulse naturally
and delivers Holly phase 6 for a low and phase 0 for a high.
[Admission](../../../Rule30/PentaTollEastStrikePortAdmission.lean) verifies
the exact pin and launch. [Alarm](../../../Rule30/PentaTollEastStrikePortAlarm.lean)
proves every-tick detection and return to the original clock.
[Source](../../../Rule30/PentaTollEastStrikePortSource.lean) composes both
turns without supplying the eastern bit as a command.

## Raw examples and diagnostic interventions

```sh
python -m research penta_toll_east_strike_port --scan --compare
python -m research penta_toll_east_strike_port --complete
python -m unittest discover -s tests -p test_penta_toll_east_strike_port.py -v
```

The [replay](penta_toll_east_strike_port.py) uses initial Toll packet 1,
then zeros through site 11. The finite eastern data begin at 12 as
`0b` pairs followed by one high end marker, matching the eight-rule
controller's input layout in that region. With one data bit the two
runs differ at site 13 alone. The bit is low or high at the pickup,
the contact and the spatial alarm as expected. The optional scan
checks the complete 4,096-tick vertical windows at −881, starting
at tick zero, through the first launch. The long replay also confirms
the slot-1 packet at 593,825.

Separate diagnostics show that flipping only site 168 at 69,108
switches the alarm in both directions. Clearing the naturally high
site −8 at 69,556 suppresses that alarm. Forcing −8 high on the low
trajectory does not create one. The surrounding cells participate in
the transfer, so this assembly cannot be treated as a drop-in free
input to the original Strike shell.

**Open boundary.** The delivered bit is an actual orbit event.
Its timing and value have no proved equivalence to a Bobbin command
or a halt. This installation opens once before returning to ordinary
quiet B75 operation. An unbounded sequence of correctly timed pulses,
including data-dependent discovery times, remains open.
