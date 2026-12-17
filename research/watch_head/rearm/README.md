# A recurrent Sentry with free eastern input

Check **00101010111 at sites 0 through 10** at every Rule 30 tick.
Initialize sites 1 through 9 to 001001010, the integer 164 with
the low site first. Every site from 10 onward is arbitrary.

With the always-active insert, the detector fires at time t exactly
when t has remainder 16 on division by 20 and the current site 9
is high. The receiver regains its entire starting condition every
20 ticks, including after a fire. No reset, time test or input is
applied during the evolution. The timing statement describes what
the fixed detector does.

This lets a single stationary detector remain ready through any
number of actual Queue commands. Every command interval of a full
Queue mount contains at least one qualified sample. The theorem
leaves open which samples a given program will drive high.

## Two western inserts

The always-active version needs 1,524 cells ending at site 0.
To build it, start with two twenty-bit columns a = 0xEFEEE and b = 0.
Emit the low bit of a at site 0. Replace the pair by
`(rotateRight(a,1) XOR (a OR b), a)`, using a cyclic twenty-bit
rotation. Continue toward the west. After 1,524 replacements the
pair is 958 × 1,025 and 640 × 1,025, the original Sentry columns
repeated twice. Use the ordinary period-155 tail from this point on.

A second version enables exactly n rounds, then stays silent forever.
Use the [command encoder](../../watch/program/watch_program.py) with `(3,3,7,3)` repeated
n times. The insert occupies 310n cells. The same period-155
exterior and the same detector work for every n. All positive sites
agree with the always-active evolution through tick 20n inclusive.
The initial row sets this limit independently of future samples.

The [state table](../../../Rule30/WatchHeadRearmTable.lean) allows a fresh
arbitrary fourteenth cell at every step. Either active or idle
rounds send the first thirteen sites back to the entrance set.
Active rounds restore the nine-bit literal as well. Site 0 never
sees a high right neighbor when it is low. This keeps the western
columns independent of the arbitrary upper suffix. At an idle
phase that could otherwise mimic a sample, site 10 excludes the
eleven-bit detector. The critical check compares all phases of both
clocks against one literal.

## Generated mark and a false alarm

Use cyclic appendants 1 and 0, marking a one at phase 1. Put
the six-bit spacer 43 at sites 10 through 15. Starting at 16 place
the four-tick Queue register computed by
`walk(55 << 10, 1 + 4 × launch(0, w))`, with zero right exterior.
For the three tapes of length at most one, the **same fifty-round
insert** gives eventual detection exactly on a source mark.

| Tape | First marked command | Fifty active rounds | Always active |
| --- | --- | --- | --- |
| Empty | Never | Never | No fire through 1,600 in replay |
| 0 | Never | Never | First fire at 1,296 |
| 1 | Step 1, generated | First fire at 976 | First at 976, again at 1,536 |
| 1 with diagnostic edit | Separate orbit | Never | Fire at 1,276 in replay |

On tape 1 the first command writes a one at tick 196. Its tap 4
encoding has site 212 low, the rightmost difference against the
other data value. The diagnostic changes that one site at that time.
Forty complete enabled rounds still follow, and the fifty-round
version never reports. The ordinary source and detector need no edit.

The continuous false alarm on 0 rules out removing the cutoff in
this example. The general rearming theorem gives an unbounded supply
of eligible instants. It does not prove that all earlier samples
stay low until an arbitrary generated mark, or that every mark
eventually drives a high.

## Verification

Import [WatchHeadRearmEdit](../../../Rule30/WatchHeadRearmEdit.lean). The
main results in the Sentry.Rearm namespace are `Armed.rearm`,
`Armed.continuous`, `candidate`, `stopped`, `Trial.generated`,
`Trial.exact`, `Trial.false_alarm` and `Trial.send`.

```sh
python -m research watch_head_rearm --diagnostic
python -m unittest discover -s tests -p test_watch_head_rearm.py
```

The Python replay checks a finite cone. The Lean proof supplies
unbounded recurrence and the claims of permanent silence.
