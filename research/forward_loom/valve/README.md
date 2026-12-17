# A physical deadline on a recurring Queue contact

On [Relay](../../compass_queue/flare_relay/README.md)'s two nonempty families, a
change to a single generated head used to postpone the alarm by 352
ticks. Add a **western countdown** to that same initial row. The
ordinary positive run keeps its original alarm date. The same edit
in a separate diagnostic now prevents every report forever.

The two fixed detectors each work on their own at **every tick**.
Use the cyclic appendants `1,1,01`, starting at phase 0 and marking a
one at phase 1. Write t = 3(m+1) for m ≥ 0.

| Input | First marked step | First `000010011` at 6..14 | First `0011` at −2..1 |
| --- | --- | --- | --- |
| `101 (101)^m 0` | t+1 | 179+209t | 205+209t |
| `001 (101)^m 1` | Never | Never | Never |

Each input writes `01` m+1 times before source step t. The negative
execution keeps writing and never empties. Both physical runs have
a one at site 47+104t on tick t+11, then a zero at 48+104t on tick
t+12. This transition alone cannot distinguish the two. Each has
`0010` at −2..1 on ticks 11j+1 for every j from 0 through 16+19t.
None of those contacts rings the four-cell alarm.

For the diagnostic only, flip the cell at tick t+12 and site 48+104t
on the positive branch. This replaces the promoted head while keeping
all other sites unchanged. Neither detector can subsequently fire.
The ordinary simulation uses no intervention or supplied commands.

## How a miss carries a value

The more general nine-cell result permits **any upper suffix**.
For n ≥ 0 put a = 9+13(n+1). Start a [Flare](../../compass_queue/flare/README.md)
gate at a with `0001` at sites a..a+3, in increasing site order.
The unmodified row x below a is the period-143 plate B(47+i−a) at
site i. Choose d ≥ 0 satisfying

~~~
38 − 13(n+1) + 39d ≡ 12 (mod 143).
~~~

Merge the western strip below. At contact j, sample **the merged
orbit** at site a+3 on ticks 11j+10 and 11j+11. If either cell is zero,
the candidate date is 11j+29+26n. The nine-cell detector reports
exactly when at least one such date is strictly less than d. The
earliest eligible date is its first report. This description explains
the dynamics. The detector itself has no input beyond its nine cells.

On a miss, if at least eleven ticks remain, the actual row eleven
ticks later again has the same form with d reduced by eleven. Its
whole updated upper word is preserved. Repeat for any number of
misses. At each return the rightmost departure from B below a is
exactly at 11−d for the **current** d. Thus the remaining count is
uniquely recoverable from a single row, without a stored tick number.

The reference row x is useful only in the proof. On an exact tie,
its first nine-cell word would be `000010011`. The whole physical row
on that tick differs from the reference in exactly one place, site 11.
The detector sees `000011011` instead. The resulting Flare shield
excludes the detector at all future ticks, even with arbitrary garbage
on the eastern side.

## Preparation and limits

Use B(12+i) with a single changed cell at site 11 as the final
western profile. Invert one Rule 30 tick at a time, imposing the
undisturbed plate B(12−39u+i) above 11−u after u inverse steps.
At depth d the resulting strip agrees with the plate both above
11−d and below 11−32d. Only the cells through 11−d replace those
of x. All inversion happens during initial encoding. Until a
candidate arrives or the gap closes, the same strip evolves forward
under ordinary Rule 30, consuming one unit of the gap per tick.

For the two families choose n = 10 and d = 223+209t. This allows
44 ticks of margin for the nine-cell report. Keep both of Relay's
fixed tails and its entire patch from site 9 on. Prepend
143(⌊d/4⌋+1) western cells, the same on both inputs of that length.
The plate, spacer, launch encoding and source restrictions of Relay
still apply. In particular the input wiring copies three endpoint
bits. It cannot distinguish all tapes. No simulation of the source
is used to set the deadline.

All cells from −134 onward are unchanged relative to Relay through
tick t+12. The passive reader can use the same broad windows to
recover the prefix and the Queue promotion. Neither detector reads
those windows. The first low pair in the positive run occurs at
contact 19t−10 for a = 152. Its passage at the lower contact a = 9
occurs at 16+19t.

The count in this construction can only decrease. There is a real
deadline fixed by input length, and the transfer law does not
implement arbitrary appends or an indefinitely writable controller.
The exact threshold law for general suffixes concerns the nine-cell
detector. The four-cell conclusion above uses the specific Relay
timings. General intrinsic cyclic tag detection and Rule 30
universality remain open.

## Verification

* [Valve](../../../Rule30/ForwardLoomValve.lean) and
  [Contact](../../../Rule30/ForwardLoomContact.lean) prove physical countdown,
  pulse rejection and renewal.
* [Merge](../../../Rule30/ForwardLoomMerge.lean),
  [Threshold](../../../Rule30/ForwardLoomThreshold.lean) and
  [Live](../../../Rule30/ForwardLoomLive.lean) prove the exact nine-cell
  comparison, single-site coincidence, physical gap and repeated tests.
* [Promotion](../../../Rule30/ForwardLoomPromotion.lean),
  [ValveRow](../../../Rule30/ForwardLoomValveRow.lean) and
  [ValvePulse](../../../Rule30/ForwardLoomValvePulse.lean) prove the finite
  encoder, unchanged upper prefix and four-cell statements.
* [ValveDual](../../../Rule30/ForwardLoomValveDual.lean) proves both readouts
  on one row, both diagnostic exclusions and the timing alternatives
  at exact coincidence and one contact later.

~~~sh
lake build Rule30.ForwardLoomValveDual
make orbit_fast
python3 -m research forward_loom_valve --count 0
python3 -m unittest discover -s tests -p test_forward_loom_valve.py
~~~

For m = 0 the [replay](forward_loom_valve.py) verifies 74 specified
rejected pulses, with reports at 806 and 832 on the positive run.
The standard deadline is 850. Changing the initial strip to close at
806 gives a tie, while 817 allows the nine-cell report. Finite replay
checks individual trajectories. The Lean theorems establish all-time
exclusion and arbitrary lengths.
