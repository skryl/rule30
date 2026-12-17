# A generated quotient digit becomes a later west input

The initial commands are identical on both runs. The two initial
headers differ only at site −2. A division command writes one digit
w at site −259. More than six thousand ticks later that digit enters
a second contact on the **west operand** side. The separator, east
operand, guard and entire tape farther west are identical on both
runs at contact.

All coordinates here refer to the unshifted station. Let b be the
initial bit at −2, with phase 0 or 4 for b = 0 or 1. Use the standard
[Radix](../radix/README.md) division command with bit 1 and
spacing 4. Follow it by the intake below. The extra delay k is any
fixed natural number.

| Tick | Site | Value |
|---:|---:|---|
| 551 | −259 | w = 1 XOR b |
| 6684 | −2 | w |
| 6693+k | −8−k through −5−k | (NOT w), 0, 1, 1 |
| 6694+k | −7−k | w |
| 6719+k | −19−k through −12−k | Packet 2 if w = 0, packet 0 if w = 1 |
| 9732+11k | −2 | w, back in phase 0 or 4 |

The returned signal first crosses a blank interval for k ticks.
A nine-tick operation with 15-bit word 15732 places the live
digit on the west side, using the complement convention of
`Radix.Pass.incoming`. The next Rule 30 tick reads it against a
low separator and high east bit. The generated cell is also bit 18
of the physical command 88362 + 262144 (1−w). It is omitted from
the common preimage. Its successor command is 370028. The receiver
accepts arbitrary data farther east than the guard, even if those
data include an old copy of w.

## Proofs and interventions

Import `Rule30.DoubleTapePentRadixIntakeAlarm`. The following names
are relative to `Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Intake`.

* `formed`, `Slot.accept`, `Slot.read` and `Slot.answer` prove the
  four-cell geometry, tail independence, actual read and two-command
  response. `Ready.causal` covers either value at the new input.
* `Open.feedback` connects the first write to the later west operand,
  read and stationary response. `Open.rearm` supplies another full
  cycle. Its next write complements the previous one.
* `change_source`, `change_slot`, `Open.source_flip` and
  `Open.slot_flip` prove that changing just one physical cell at
  either date reverses the later read and response.
* `Alarm.single` and `Alarm.physical` give the one-site initial
  difference and the finite encoding between period-101 western
  stock and blank eastern stock. `Alarm.first`, `Alarm.At.single`,
  `Alarm.At.first` and `Alarm.control` prove the fixed detector result,
  including all times preceding an intervention. The negative cases
  remain quiet forever.

For k = 0 the finite encoding translates the station flag from −2 to
294425. The detector at −60 through 3 first fires at tick 2021270 for
b = 1. The b = 0 run stays quiet. Complementing site 294168 at 551
or site 294419 at 6693 swaps those outcomes. A raw replay scanned all
ticks through 2021270 for both initial headers and both interventions
on the positive instance.

```sh
lake build Rule30.DoubleTapePentRadixIntakeAlarm
python3 -m unittest discover -s tests -p 'test_double_tape_pent_radix_intake.py' -v
python3 -m research double_tape_pent_radix_intake 1 --scan
python3 -m research double_tape_pent_radix_intake 0 --scan
python3 -m research double_tape_pent_radix_intake 1 --edit source --scan
python3 -m research double_tape_pent_radix_intake 1 --edit slot --scan
```

The extra travel time and the command stream are fixed in advance.
One returning bit supplies one operand. A cyclic tag computation
still needs a growing queue and a way for data to choose how much
of that queue to consume or extend.
