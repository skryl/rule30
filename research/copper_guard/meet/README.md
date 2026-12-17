# Two generated Queue heads meet at the same tick

At **tick 444** a genuine fourth command on each of two Rule 30
executions reads a generated head at **site 31**. Both original tapes
have been consumed in full. The two generated tapes are 01 and 11.
They trigger different next operations.

Observe only sites **0 through 8** for **011011011**, on every tick
from initialization. The first occurrence on input 1 is at **tick
604**, exactly when the tape first becomes empty. Input 110 continues
forever and the word never appears. The initial rows differ at exactly
one cell. The same four-tick strobe, tap rank, program header, physical
contact and detector work on both branches.

## Commands

The three cyclic appendants are **11, ε, 01**. Each row of the table
is an actual command boundary. The physical times agree again after
the first three commands.

| Command index | Input 1, tick | Tape | Input 110, tick | Tape |
|---:|---:|---|---:|---|
| 0 | 0 | 1 | 0 | 110 |
| 1 | 100 | 11 | 388 | 1011 |
| 2 | 108 | 1 | 396 | 011 |
| 3 | 444 | 01 | 444 | 11 |
| 4 | 540 | 1 | 2,012 | 111 |
| 5 | 604 | ε | 2,076 | 11 |

On the short input the third command appends 01. On the long input
the first command appended 11 and the other two consumed the remaining
initial bits. In both cases the new head controls the phase-zero rule.
The surviving tail is the same one. The short branch simply pops the
zero. The long branch appends 11 and eventually reaches a productive
cycle, with identical nonempty configurations at commands 9 and 15.

The timing follows from the Binary age formula. The launch ages of
the initial tapes are 9 and 25. The ages of the generated tapes at
index 3 are 120 and 136. Both differences are 111 strobes. The next
moves cost 24 and 392 strobes respectively.

## Physical input and checks

[The encoding](../../../Rule30/CopperGuardMeetBoard.lean) has 18,178 cells
from −18,572 to −395 between a period-533 left exterior and blank
right exterior. Rewind the common quiet target 444 ticks. The target
is the phase-four Canal up to site zero, then 49 bits of
`0x16447d810d0c7` in increasing significance, then zeros. Write the
second input bit, default zero, to site −413. All other cells are
identical. The program header 1101 begins at −398. No source execution
or stopping test is used by the installer.

* [Source](../../../Rule30/CopperGuardMeet.lean) and [contact](../../../Rule30/CopperGuardMeetContact.lean)
  prove that both launches are live, that the moving Queue parses
  their generated words and that their next move lengths are unique.
  The common rank-four tap is the ray t − 413. The short branch still
  admits the correct empty parse at tick 604.
* [Initial strip](../../../Rule30/CopperGuardMeetPlate.lean) and
  [scan](../../../Rule30/CopperGuardMeetScan.lean) exclude every premature alarm.
  The quiet branch reaches the permanent Canal lock. Its silence is
  an infinite result.
* [Diagnostic copies](../../../Rule30/CopperGuardMeetEdit.lean) flip only site
  31 at tick 444. Each edit excludes every parse with the original
  head at every address. Raising the low suppresses the alarm through
  tick 604. Lowering the high causes a first alarm at tick 516.
  The clean executions have no interventions.
* [Simulation](../../../Rule30/CopperGuardMeetResult.lean) uses the actual
  Queue durations through emptiness or forever. On both inputs the
  fixed detector is equivalent to eventual source exhaustion.

```sh
lake build Rule30.CopperGuardMeetResult
make orbit_fast
python3 -m research copper_guard_meet
python3 -m unittest discover -s tests -p test_copper_guard_meet.py
```

The numerical tests reconstruct the entire finite patch and replay
every detector sample through tick 604 with Python and the native
runner. The active detector trace was selected by finite search.
The two input lengths already distinguish the outcomes. This
construction gives a simultaneous genuine generated command on a
restricted pair. It gives no general mechanism for recognizing a
terminal command at an unknown time.
