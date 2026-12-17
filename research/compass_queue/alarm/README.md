# Short false alarms at every absolute site

Consider the [Queue](../overview/README.md) encoder with a one-rule cyclic
tag program. A one appends a one. A zero appends nothing. A tape with
any one therefore runs forever, while `00` halts in two steps.

**At every fixed integer site, every four-bit string occurs on some
nonhalting input.** The string can run along four consecutive sites
or along four consecutive ticks at that single site. The tape and the
tick can depend on the requested observation. This is an infinite
theorem about the original finite patches and zero backgrounds.

For example, at absolute site 1,024 the tape `01` shows four consecutive
ones starting at tick 1,049. Its queue never empties.

## What this rules out

* Every continually armed spatial detector of length at most four has
  a false positive, wherever it is placed.
* An arbitrary acceptance test on the last four bits of one column
  also fails when applied at every full window. If it accepts anything,
  it accepts a nonhalting trace.
* Even the two interior sites one tick after four consecutive sites
  add no information, by the Rule 30 update. This covers every test
  on a two-site, two-tick rectangle.

These statements apply to one particular program in the Queue family.
The one-entry example rules out a uniform solution of these forms for
all cyclic tables, even allowing site and predicate to depend on the
program. A designated universal table could behave differently. Longer
patterns, filters retaining state, scheduled arming and alternative
encoders remain open. The result is compatible with the
[restarted observer](../echo/README.md).

## Proof

The raw seed has four ones at positions 0 through 3 and zeros elsewhere.
The compiled row for a tape `w` is the right-moving frame after
`N = 64 (body(w) + 1) + 1` ticks. Thus site `i` at physical time `t`
reads diagonal `i − t` at raw age `N + t`. The detector's position stays
fixed throughout.

**Left and middle.** Tape `1` has age 449. A packed check at every
site from −906 through 5 sees all 16 strings in both directions
starting by tick 205. In the left-moving frame, the first 232 sites
from −898 through −667 return after eight ticks, along with the
entire blank half-line to their left. The update there depends only
on that same half-line. Thus moving a witness eight sites left and
eight ticks later preserves it whenever its left-moving coordinates
are at most −667. Representatives from −905 through −898 cover every
remaining site, with no limit on the number of translations.

**Right.** Put `i = 6 + u` with nonnegative `u`. On 47 right-moving
diagonals from 3 down to −43, the raw seed returns after 1,048,576
ticks. Each column is computed by parallel prefix XOR. The kernel
independently checks its initial bit and the exact recurrence

```text
C[j,t+1] = C[j,t] XOR (C[j+1,t] OR C[j+2,t])
```

including the wrap at the final tick. For every residue of `u`, the
proof tries 43 nonhalting tapes and 47 choices of `n` from 0 to 46.
The physical start time is `u+n` for a temporal window and `u+n+3`
for a spatial one. All samples lie on the certified diagonals or
the blank region to their right. A second bit-parallel check verifies
coverage for all residues and target strings. Induction on the
recurrence lifts it to unbounded time and distance.

## Verification and replay

* [Source and masks](../../../Rule30/CompassQueueAlarmCode.lean)
* [Left half-line](../../../Rule30/CompassQueueAlarmNear.lean)
* [Right-edge recurrence](../../../Rule30/CompassQueueAlarmEdge.lean)
* [All phase residues](../../../Rule30/CompassQueueAlarmRight.lean)
* [Absolute-site obstruction](../../../Rule30/CompassQueueAlarm.lean)

All finite certificates use Lean's kernel. The Python witness finder
uses scalar right-frame states and a separate left-frame recurrence.
With `--replay` it also builds the actual finite patch and checks the
literal observation on an independent light cone. Full replay can be
costly for large sites and long tapes.

```sh
lake build Rule30.CompassQueueAlarm
python3 -m unittest discover -s tests -p test_compass_queue_alarm.py
python3 -m research compass_queue_alarm 1024 1111 --time --replay
python3 -m research compass_queue_alarm 1048582 0000 --replay
```

The two sample replays passed with the native AVX-512 runner.
