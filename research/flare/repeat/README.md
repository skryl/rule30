# A generated head controls permanent silence on a 16-cell patch

The cyclic tag program has one instruction. Delete the first letter.
On a one, write a fresh one. The initial tape is either `0` or `1`.
Mark a one as the event of interest and continue the program after
a mark. The tape `0` drains without marking. On `1` the program
replaces the entire tape at every command.

Install `0x9ab8` on zero and `0x8ab8` on one, low bit first, at
sites 9 through 24. Use Flare's `bit(38+i)` west of 9 and zeros
east of 24. The input changes only site 21. No inverse installation,
launch schedule or intervening changes are needed.

| Tick | Sites | Input 0 | Input 1 |
| ---: | --- | --- | --- |
| 0 | 21 | 1 | 0 |
| 6 | 26, 27 | 00 | 11 |
| 9 | 23, 29 | 00 | 11 |
| 71–72 | 2 | No double zero | First double zero |
| 73 | −2 through 1 | No signal | First 0011 |

The [moving Queue clock](../../../Rule30/FlareRepeatClock.lean) has period
one and a literal one-bit header at 24. Its tap 1 is at moving
address 21 with inverted polarity. Tap 2 is at 20. On the marked
run the ordinary Binary command dates are 0, 9, 27, 63 and in
general 9(2ᵏ−1). At tick 9 the original one is gone. The new one
is the actual head at site 20+9. The [source proof](../../../Rule30/FlareRepeatSource.lean)
includes its parse and the unique physical duration of every later
command. The zero input reaches the empty tape at tick 3.

## Which bit drives the alarm

At tick 6 the [whole rows](../../../Rule30/FlareRepeatCausal.lean) differ at
exactly two sites, 26 and 27. At tick 9 flip just the generated
head at site 29 in a diagnostic copy. No high-head parse remains
at **any rank** for that reader. The [two alarms](../../../Rule30/FlareRepeatVeto.lean)
remain silent forever. Flipping only site 23 at the same tick also
blocks both alarms forever. The unedited receiver starts monitoring
on tick zero. [Alarm](../../../Rule30/FlareRepeatAlarm.lean) proves no earlier
report on the original trajectory.

This is a causal test on a real later command. It does not prove that
the first command independently launched a packet and lost it in
transit. The original input and its regenerated copy are correlated.
A marker on a general cyclic tag program still needs a physical
connection that filters all its ordinary steps.

```sh
lake build Rule30.FlareRepeatCausal
make orbit_fast
python3 -m research flare_repeat
python3 -m unittest discover -s tests -p 'test_flare_repeat.py'
```

The native replay also checks separate tick-6 edits through a finite
horizon. Infinite silence for the unmarked tape and the two tick-9
edits follows from entry into a protected band.
