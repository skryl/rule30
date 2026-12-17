# One controlled bit on the eleven-tick oscillator

**An external controller can write and reread this register indefinitely.**
One fixed pin operation can also test the stored bit and send the actual
site-3 alarm on a match. The unconditional command schedule may continue
forever after the match. The controller supplies edits during the run,
so this experiment gives neither an autonomous cyclic-tag halt signal
nor a universality theorem.

## Timing

At the beginning of a frame, take a row in either of the two recurrent
classes in [Cadence](../cadence/README.md). At this instant an operand
of 42 means zero and 79 means one. The entire eastern continuation
beyond site 35 is free.

| Offset | Physical observation or action |
| --- | --- |
| 3 | Site 3 is low, site 31 is low and site 27 holds the bit. |
| 8 | Site 3 is high, site 30 is high and site 27 holds the same bit. |
| 10 | After reading the row, apply the assigned operation inside sites 22 through 34. |
| 11 | The next frame begins with the new bit, or the alarm is in flight. |
| 43 | On the terminal branch the site-3 trace first differs from the clock. The last five samples are 11101. |

Each command is a pair of outcomes in input order zero, one. So `1H`
turns zero into one and selects the alarm on one. Its physical action is
always to force site 22 low. It can be scheduled with no knowledge of
the current bit. For `H0`, force sites 24 and 25 high. The two actions
together give the unconditional alarm.

| Command | Action | Clear mask | XOR mask |
| --- | --- | ---: | ---: |
| 00 | Store zero | 3998 | 3866 |
| 01 | Keep the bit | 15872 | 16286 |
| 10 | Toggle by ordinary Rule 30 | 0 | 0 |
| 11 | Store one | 10142 | 644 |
| 0H | Alarm on one, keep zero | 3484 | 3354 |
| 1H | Alarm on one, otherwise set one | 2 | 0 |
| H0 | Alarm on zero, otherwise set zero | 24 | 24 |
| H1 | Alarm on zero, keep one | 7826 | 4236 |
| HH | Alarm on either input | 26 | 24 |

Mask bit zero corresponds to site 21. Clear the selected bits first,
then XOR the indicated bits. All nine commands together use eleven
distinct pins. Natural Rule 30 toggles the class every eleven ticks,
so leaving the register undisturbed preserves its value every 22 ticks.

## What is checked

[QuickStopCadenceMemoryTable](../../../Rule30/QuickStopCadenceMemoryTable.lean)
checks 29 admissible tick-ten words, both possible values of the fresh
eastern cell and nine commands, giving 522 local cases. The unmodified
successor identifies the old class by its natural toggle. Every
nonterminal command restores one of the two classes within a single
Rule 30 step of the edit.

[QuickStopCadenceMemoryStream](../../../Rule30/QuickStopCadenceMemoryStream.lean)
proves both physical reads for any live frame of any infinite command
stream. The control path never branches on the alarm. On a stream with
no terminal selection, the trace at site 3 stays `10101111100` repeated.

[QuickStopCadenceMemoryResult](../../../Rule30/QuickStopCadenceMemoryResult.lean)
proves that if the first terminal selection occurs in zero-based frame
`n`, the sole 11101 ends at tick `11*n+43`. The site-3 bit there is high
instead of low. Later edits cannot cancel it or cause another report.
[QuickStopCadenceMemoryLoss](../../../Rule30/QuickStopCadenceMemoryLoss.lean)
proves that from tick `11*n+66` onward, every block of 45 samples
includes a disagreement eleven ticks apart. These conclusions allow
arbitrary later commands.

## Replay

```sh
python -m research quick_stop_cadence_memory
python -m research quick_stop_cadence_memory '11 01 1H 00 10 HH'
python -m unittest discover -s tests -p test_quick_stop_cadence_memory.py
```

The default program reads 0, 1, 1, 0, 1, 1 and selects the alarm on
frame five. The physical report ends at tick 98. The raw runner accepts
flips, so the replay computes which assigned pins differ from their
requested levels in a packed Rule 30 simulation. A second full replay
applies those flips and checks all the assigned levels, even after the
alarm. Reads and expected outcomes play no part in generating the edits.

## The missing physical connection

The neutral class is closed under arbitrary continuations past site 35.
A sender that stays entirely outside the protected interval cannot
modify this register by changing the more distant initial row. An
autonomous design needs a different open interface or a mechanism
inside that interval. This experiment identifies exact local changes
that suffice once that mechanism exists. The two recurrent values
correspond to one or two pairs at the start of an ordinary Cadence
loop. Edited histories have a one-bit interpretation here. No claim is
made that the multi-contact tape decoder survives arbitrary writes.
