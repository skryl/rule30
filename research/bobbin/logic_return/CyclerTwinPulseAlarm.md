# A fixed head pattern for exhaustion after reloading

Use the [five-sweep reloading gate](CyclerTwinPulseReload.md)
with a particular pair of terminal programs. Start watching the
bit consumed at each command, including during setup. The same
210-bit word works for every list of pairs, every list length and
every accepted sequence of counts.

~~~text
(10000 repeated 21 times) followed by (01000 repeated 21 times)
~~~

[Reload.halts](../../../Rule30/BobbinLogicReturnCyclerTwinPulseAlarm.lean)
proves that this word occurs **if and only if the binary source
eventually empties**. The observer needs neither an index modulo
five nor a stopping time. It reads one bit per command and never
appends anything. The theorem assumes that each selected count
has residue 0 or 3, as in the reloading gate.

## What prevents a false signal

Record the absolute command index modulo five for each high bit
consumed. Call these residues labels. In the startup record every
21 consecutive labels include a 1 or a 3. This includes windows
that span multiple sweeps.

The [packet proof](../../../Rule30/BobbinLogicReturnCyclerTwinPulseShield.lean)
counts consecutive labels outside that pair. Under either entering
phase, every input row of a packet passes the same check. Start with
count 10, never exceed 20 and finish at most at 10. A smaller
incoming count can only reduce those values. Whole packets, empty
segments and arbitrary runs of the compensating threes therefore
concatenate safely. The final release packets satisfy the same
check. On the continuing branch only label 1 is ever added after
release.

An occurrence of the proposed word would give 21 consecutive
copies of some label d followed by 21 copies of d+1 modulo five.
At least one of these labels is outside the pair 1 and 3. This
rules out every match finishing before or at the release boundary
and every match at any time on the continuing branch.

## The two outcomes

Count sweeps from release. The continuing arm keeps one high at
label 1 and rear phase 4. For the stopping arm use the following
sequence, where a power denotes a run of high labels.

| Sweep | Rear phase | High labels |
|---|---|---|
| 0 | 0 | `0^21 1^21 3` |
| 1 | 1 | `0^21 2^21` |
| 2 | 1 | `1^21 2^21` |
| 3 | 1 | `3^21 2^21` |
| 4 | 2 | `3^21` |
| 5 | 3 | none |

The binary queue at the beginning of sweep 2 is exactly the
marker. The final sweep with no highs consumes the remaining
low bits. Thus a match predicts exhaustion before the source runs
out of commands.

## A shorter signal for the delayed list

The [one-way scan](CyclerTwinPulseScan.md) has a simpler
observation. [Scan.alarm](../../../Rule30/BobbinLogicReturnCyclerTwinPulseBell.lean)
proves that two adjacent high bits at the head of the current queue
appear precisely on the growing arm. They occur arbitrarily late.
On hold they never appear, even during startup. This result assumes
the first nonzero residue is 3 or 4. It distinguishes two live
orbits and is a different criterion from source exhaustion.

Neither detector is a local pattern in Rule 30. The repeated gates
still spend installed count fields. The results leave open an
autonomous physical interpreter and a replenishing program.

## Replay

The [literal command replay](bobbin_logic_return_cycler_twin_pulse_alarm.py)
keeps partial matches across sweep boundaries. It uses the same
terminal programs as the proof. The final column is the number
of commands consumed through the end of the first match.

| Pairs | Initial bits | Commands to release | Commands to signal |
|---|---|---|---|
| (5, 2) | 187,726 | 567,296 | none |
| (8, 2) | 188,776 | 572,231 | 573,126 |
| (5, 1), (3, 0) | 4,434,391 | 13,531,741 | 13,532,636 |
| (8, 1), (3, 0) | 4,435,441 | 13,559,141 | none |

The replay is finite. The all-time negative case follows from the
Lean proof.

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinPulseBell Rule30.BobbinLogicReturnCyclerTwinPulseAlarm
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_alarm 5 1 3 0
python3 -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_pulse_alarm 8 1 3 0
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_pulse_alarm
~~~
