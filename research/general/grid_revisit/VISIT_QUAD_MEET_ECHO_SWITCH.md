# Repeated zero reads and a selectable clamp

A 632-ray Rule 30 circuit receives an unbounded pulse count i and a
separately encoded command b. The command decides whether to keep i or
cap it at one. The same following tape is available after either command,
including when i is zero.

| Command b | Incoming i | Pin at +216 | Residual count at +408 | End marker |
| --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 0 | F |
| 0 | positive | 0 | i | F |
| 1 | 0 | 0 | 0 | O3 |
| 1 | positive | 1 | 1 | F |

These are unedited orbits. The pin is the first ray of the receiving
field. At +216 it equals `b XOR (i = 0)`. The nearby [Echo](VISIT_QUAD_MEET_ECHO.md)
report at +220 is high exactly for positive i. Both are actual cells.
A count is measured in groups of four Q pulses. F is the usual
26-trit end marker, and O3 is the nine-trit sequence `202121212`
recognized by the three-mode arithmetic circuit.

## When to read

The keep command also runs on the original infinite periodic Echo
background. Looking at the next 632-ray cut **408 ticks** later
recovers the full input, including zero, and the same untouched
decrement plate. Every gate can be read again forever. Starting at 2h,
the cells at tick `220 + 408k`, position `−92 − 224k` are high exactly
when h is positive.

At a **456-tick** interval the same positive pulse train has advanced
another four periods, leaving one fewer unit at the next cut.
The [decrement result](VISIT_QUAD_MEET_ECHO.md) shows the underflow marker
and the altered continuation at that later date. These are two families
of observations on the same physical orbit. Neither interval is a
runtime choice made by the automaton.

The clamp command makes a different change. It supplies a western
program prepared in advance so that the first receiving cell at tick
216 holds the command XOR zero. A positive count under command 1 now
ends in exactly one unit. This is an autonomous change of the pulse
train at the same date and position as the keep result. The physical
program is prepared independently of i. Its initial encoding may differ
in many sites between commands. For positive i the difference at the
receiving boundary has reduced to a single cell by tick 216.

## What can follow the switch

On command 1 the 426-ray recovery word consumes another 312 ticks.
The result at +720 is an ordinary M0 marker for zero or M1 for
positive, with zero residual pulses and the same arbitrary following
tape. On command 0 with positive i this recovery word gives M1 with
i−1 units left. The latter assertion requires positive i.

A separate intervention tests causality. For positive i, replacing just
the +216 pin with 0 keeps all i units. Replacing it with 1 leaves one.
For i at least two the two outcomes differ regardless of the programmed
value. An independent experiment with command 0 sets only the +220
report low and also reduces the next count to one. These interventions
test the wiring and are unnecessary for the ordinary computation.

The positive and zero branches are now usable by later arithmetic. The
count is lost when the clamp is set on an input larger than one. The
command is still supplied by the program. This does not yet provide a
free-running conditional jump preserving an unbounded second counter.

## Replay

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_switch 7 1 --keep 3
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_switch 7 1 --keep 3 --flip command
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_switch 7 0 --keep 3 --flip report
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_visit_quad_meet_echo*.py'
```

The three runs begin at 14 and observe three earlier positive reports.
They then deliver counts 1, 14 and 1 respectively, with the same sample
payload. The runner samples each pin before applying any requested
flip. It uses complete four-pulse groups and the observed F or O3 marker
to decode the residual count. The finite replay requests only the
specified payload, while the Lean result covers the whole following tape.

## Lean entry points

The names below are relative to
`Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo`.

* [Keep.read](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoKeep.lean)
  and [Keep.gate](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoKeepLoop.lean)
  certify the nondestructive observation and its infinite recurrence.
* [Switch.alter](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoSwitch.lean)
  localizes the zero branch to the first three receiving records.
* [Switch.positive and Switch.zero](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoSwitchRun.lean)
  certify the two physical return paths.
* [Switch.run and Switch.recover](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoSwitchRecover.lean)
  certify the unedited computation and the conversion to ordinary arithmetic.
* [Switch.select](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoSwitchPin.lean)
  and [Switch.installed](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoSwitchRow.lean)
  expose the +216 pin and its causal effect on an ordinary Rule 30 row.
* [Clamp.causal](../../../Rule30/GridRevisitVisitQuadPulseBeatMeetEchoClampPin.lean)
  establishes the independent +220 report intervention.
