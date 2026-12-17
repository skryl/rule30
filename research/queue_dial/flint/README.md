# The moving sender drives a different cell

[Flint](../../../Rule30/QueueDialFlintResult.lean) uses **a single moving
cell one position west of the sender** for every binary command
and every compiled Penta report. No sample of the sender or of
any cell east of it enters the receiver.

At a report, flip only the sender when a 92-tick observation
starts. This reverses the downstream verdict, even if the
receiver chose to start partway through the available plateau.
Its first observation stays unchanged. The flip is a diagnostic.
Ordinary execution has no edits.

**The observation times still require external control.** The
same literal marker occurs before the first command on every
compiled input. The result gives a physical connection over
one cell in the moving frame. It does not reach a fixed site
or implement the external timing mechanism.

## One channel for the whole computation

Keep the [Dawn](../dawn/README.md) installation and public path.
If the earlier probe is at x on tick t, record only site x−1.
At each of the same four-lap and six-lap appointments, sample
that channel at offsets 0, 2, 17, 21 and 23. Read the resulting
five bits as an integer, earliest bit most significant.
The [decoder](../../../Rule30/QueueDialFlintPort.lean) accepts exactly
the following ten integers.

```
1   5   6   7   9   22   24   25   26   30
```

The first accepted appointment on a ray selects the command.
Four laps means consume a zero. Six laps means consume a one
and write the selected appendant. With two rejections try
the next ray. [Path](../../../Rule30/QueueDialFlintPath.lean) proves
both readings fit before the next pulse and every gauge
update follows the binary source. The observer still holds
two unbounded widths and a phase pulse relative to the public
clock. That phase encodes the remaining queue. The Penta
calendar selects report commands.

## Reporting with a literal word

In the late plateau of each attempted ray of a report, take
any 92 consecutive ticks. Search for this 25-tick pattern,
where each question mark is ignored.

```
0?1?0?????????1?1??????01
```

The pattern appears on the accepted high ray. It never appears
within a low late plateau or an earlier rejected attempt.
[Compiled.detected](../../../Rule30/QueueDialFlintResult.lean) proves
the existence of an enabled occurrence exactly when the
two-counter source terminates. Any cofinal selection of reports
suffices provided the observer keeps servicing the intervening
commands.

## Why the connection works

In the moving frame the receiver updates by XOR with the OR of
the sender and its eastern neighbor. During the plateau those
two drivers are the known 68-tick western cycle, with only the
sender possibly inverted. The receiver starts with an arbitrary
bit. [Wave](../../../Rule30/QueueDialFlintWave.lean) checks all resulting
columns against the local rule. Each repeats after 136 ticks.
[Stamp](../../../Rule30/QueueDialFlintStamp.lean) proves that a high
column has a marker start within any 68 consecutive ticks.
An additional 24 ticks complete the last possible word.

A flip on the sender at the start of any such strip persists
along its moving ray. The eastern neighbor is unaffected.
[Relay](../../../Rule30/QueueDialFlintRelay.lean) and
[Plate](../../../Rule30/QueueDialFlintPlate.lean) prove the complementary
verdict with the entire western continuation left arbitrary.

[Warm](../../../Rule30/QueueDialFlintWarm.lean) proves the startup
collision. In block z+12 the channel at offsets 10 through 34
reads `0110011010101110101101001`. This passes the same
marker test even on a nonterminating input.

## Verification

```sh
lake build Rule30.QueueDialFlintResult
make orbit_fast
python3 -m research queue_dial_flint
python3 -m unittest discover -s tests -p test_queue_dial_flint.py
```

The [replay](queue_dial_flint.py) checks all 48 local
combinations of phase, sender state and receiver state. It
tests 136 strip starts per case, four diagnostic flips per
case and the startup cone. The finite replay uses the proved
local reductions. The unbounded report theorem is in Lean.
