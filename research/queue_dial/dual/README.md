# A generated head bit chooses between two physical pulses

[Dial Branch](../branch/README.md) recognized the first generated
one of eight cyclic tag executions. Its timing could also have been
explained by the detector distinguishing the inputs through other
sites. Here **both candidate guards pulse on every input**. Neither
guard reads the head site. Its raw value alone chooses which pulse
to pass. A one-cell change on a diagnostic copy exchanges the two
pulses and gives the alternate vote.

## Ordinary runs

Use the unmodified [Solo installation](../solo/README.md) and
inspect the current 75 cells at t + 1 through t + 75 from tick zero.
Number sites relative to t. The first guard E passes at command 8,
after the original tape has been consumed. Guard L passes 86,016
ticks later. Both recur every 67,108,864 ticks with no other hits.
Both ignore sites 18, 24 and 35. Site 35 is tap 9, the raw head
of the entirely generated word `c 1111 !b 01 !a` at command 8.

| Site 35 | Selected guard | Output on that guard |
| --- | --- | --- |
| 1 | E | NOT (site18 AND site24) |
| 0 | L | (site18 XOR site34) AND site24 |

On the ordinary runs, site 35 has the same value c at both
candidates. The early branch computes a OR b. The late branch
computes a AND b. The selected pulse thus carries the majority of
a, b and c. This agrees with the predicate that the cyclic tag
source eventually empties. No other positive occurs.

The first selected pulse is at the first generated one reaching
the actual Queue head. If c is zero, popping the zero costs
768 Queue strobes, so the later pulse is command 9. When c is one
the later pulse is suppressed. In that case it need not coincide
with a command.

## Diagnostic test

Copy the command-8 row and flip only site 35. E still passes, L
still fails. Run the altered copy under Rule 30 for 86,016 ticks.
Both guards stay off on **every** intervening tick. At the second
candidate E fails and L passes. Site 35 is now !c at both candidate
times. Site 34 becomes one at the later candidate, and the XOR in
the output gate accounts for the changed polarity. This reverses
the selected time. The selected vote equals the verdict for the
source with c complemented, including the cases where changing c
changes whether the source empties.

L includes four masked patterns for the changed continuations in
addition to its 16 ordinary patterns. None of those four can occur
on any ordinary run. They are part of the fixed detector on all
inputs. The diagnostic comparison covers the first pair only.
The edited row need not parse as the alternate complete queue.
The infinite silence theorem concerns the ordinary nonhalting
runs.

## Verification and scope

* [Ordinary film](../../../Rule30/QueueDialDualFilm.lean),
  [patterns](../../../Rule30/QueueDialDualGuard.lean),
  [all-tick equivalence](../../../Rule30/QueueDialDualSelect.lean)
* [The edit](../../../Rule30/QueueDialDualEdit.lean),
  [every intervening tick](../../../Rule30/QueueDialDualFlight.lean),
  [switching and alternate vote](../../../Rule30/QueueDialDualShift.lean)
* [Two physical schedules and live-command timing](../../../Rule30/QueueDialDualResult.lean)
* [Literal patterns and independent replay](queue_dial_dual.py)

```sh
lake build Rule30.QueueDialDualResult
python3 -m unittest discover -s tests -p 'test_queue_dial_dual.py'
python3 -m research queue_dial_dual --full 110
```

The unrestricted all-tick statement applies to this eight-input
family. The detector is a moving, periodic predictor. The next
step is a sender whose candidates follow arbitrarily many possible
source commands, with a quiet stationary receiver.
