# A genuine generated head carries the first alarm

[Exact detector](../../../Rule30/CopperGuardPierResult.lean) ·
[Moving execution and intervention](../../../Rule30/CopperGuardPierTrial.lean) ·
[Clock](../chime/README.md)

For all natural counters X and Y, use the same fixed eight-rule Track
interpreter, the same four-label [comparison program](../../../Rule30/CopperGuardChimeCompare.lean)
and the same stationary detector. The initial row is a translated
finite patch between the period-143 Flare exterior and a blank right
exterior. Rule 30 runs without interventions.

* **X ≤ Y.** The clock at zero keeps its eleven-tick rhythm forever.
  The raw tape grows beyond every bound and the alarm never fires.
* **X > Y.** The very first armed clock failure is exactly the arrival
  of the ray carrying a generated queue head. At this launch the whole
  initial tape has already been consumed. Every earlier command has its
  usual physical moving parse and unique next wait.

The [one-cell diagnostic](../../../Rule30/CopperGuardPierTrial.lean) flips that
head at launch and resumes Rule 30. It excludes every moving parse with
the old head, preserves every earlier station reading, and reverses the
decisive reading. The first alarm is suppressed. This statement allows
other alarms later. The edit is a separate experiment.

## One stationary test

Let H = 15 plus the raw header length. Its value is fixed once the
program table is fixed. At **every** window of H+23 site-zero samples,
require both of the following.

1. Some sample in the first eleven is high.
2. The last sample differs from the one eleven positions earlier.

The first condition excludes the blank approach and header. The second
detects the first genuine loss of the ongoing rhythm. The equivalent
[one-row test](../../../Rule30/CopperGuardPierWindow.lean) is a fixed Boolean
predicate of the strip of radius H+22 centered on zero. This is a
large finite stencil. Neither version asks for an input length, a
command number, a phase, or a time limit.

## Layout and proof

Let L be the initial raw tape length, b its second bit as a number
and A its initial binary age. Let S be the [master stride](../../../Rule30/CopperGuardChimeClock.lean).
The [installation](../../../Rule30/CopperGuardPierPitch.lean) places the station
at master column

```
M = S · 8 · 2^L · (1 + b) · (2 A² X − 2 A² Y − 1).
```

The master is initialized at time S·A and shifted to put that column at
zero. This uses ordinary arithmetic on the initial load and counters.
No future queue state, command budget, halt time or stopping test is
supplied to the encoder.

The first generation appends twelve bits per eight-bit record. Its
first record begins with two or three zeroes and a high, depending
on b. Thus the high is read at command j = L+2+b. This
[generated read](../../../Rule30/CopperGuardPierHead.lean) occurs on both branches.

On X > Y, M is an odd multiple of S·2^(j+1). The factor A² leaves
enough distance for the actual launch. The rightmost disagreement
of this shifted clock and the undisturbed clock is exactly the head
ray. Rule 30 carries such a disagreement east at unit speed. The
[flight proof](../../../Rule30/CopperGuardPierFlight.lean) identifies its crossing
as the first [armed alarm](../../../Rule30/CopperGuardPierBell.lean). The
[veto](../../../Rule30/CopperGuardPierVeto.lean) follows the same ray from
the launch edit to that exact crossing.

## Remaining gap

The two-counter comparison is a restricted family. Initial displacement
selects the sign and the address of the arriving ray. The contact is a
real generated read, but the head is high on both branches and the alarm
can precede exhaustion. Nothing here selects a terminal event of an
arbitrary program with an unknown outcome.

Build with `lake build Rule30.CopperGuardPierTrial`.
