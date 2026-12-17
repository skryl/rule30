# A faster alarm on one column

On [Chime](../../tempo/field_carry_chime/README.md) and
[Recur](../../tempo/field_carry_recur/README.md), a marked contact at site −1066
now has a local report at **site −8720 exactly 8,127 ticks later**.
The previous detector needed 39,418 ticks. Both detectors catch
the same marks, including every mark in an infinite sequence.
The observer never sees a queue, phase, launch time or input length.

On the two Chime inputs that differ only at site zero, the positive
reports at ticks **158,449**, **606,112**, **1,053,775** and every
447,663 ticks thereafter. The other input never reports. Flipping
one of the two raw contacts on turn one suppresses every report
in the positive experiment. Flipping both restores the full list.
The unedited executions require no intervention.

## What to record

Consider every sequence of 149,218 consecutive ticks at the one site.
Let bit 0 be the oldest sample. The detector needs only **277** of
these bits for each candidate window.

| Offsets within the window | Required bits |
| --- | --- |
| 0 and 149217 | Both zero |
| 60562, 60590 and 60599 | All zero |
| 53, 155, 258 and 361 | 1, 1, 0, 1 in order |
| 53 + 101i for i = 4 through 271 | All one |

Report at the last tick if all the checks agree. Advance by one tick
regardless of the outcome. This is a bounded history test. A sliding
implementation still reads the column continuously and may retain
the whole window. The 277 count measures the number of positions in
each decision.

## Why it works

Each turn lasts 149,221 ticks. Starting at offset 9,184 the receiver
guarantees 121,715 consecutive samples of a known wave. A positive
wave lowers exactly three highs, at offsets 44, 46 and 48 within
that wave. The rest of the turn can be treated as unknown.

Two consecutive positive waves certify that the later launch was a
marked one. Use the **last** changed bit of the first wave and the
**first** changed bit of the next. Their separation is 149,217 ticks.
The three samples near 60,000 locate the phase modulo 101 when they
land on the periodic portion of a wave. The remaining samples exclude
misalignment even when a candidate begins outside the guaranteed part
of a turn. This also rules out a false alarm during startup.

For example, on the positive twin the first window starts at tick
9,232. A new marked command is read at tick 150,322. The last bit
arrives at tick 158,449. The input to the matching code consists entirely
of ordinary samples of site −8720. The launch times are annotations.

## What is optimal

Assume only the guaranteed waves. Allow arbitrary data in the gaps
and any sequence of positive and negative waves. Require a fixed
sliding predicate to report at least once exactly when two consecutive
waves are positive. The following two bounds are sharp for this model.

1. **At least 149,218 consecutive ticks of history.** Consider a
   single isolated pair of positive waves. Any reporting window has
   to distinguish both ways of deleting one of the positives. It must
   begin by tick 9,232 and still include tick 158,449.
2. **At least 277 fixed offsets at this minimum length.** Both
   endpoints are necessary. Shift a negative trace so that the
   candidate begins 53 + 101i ticks before its next certified wave,
   with i from 0 through 271. To reject each placement, one sample
   must fall in its own eight-position interval. These 272 intervals
   are disjoint. For fifteen more placements, any two additional
   offsets still miss at least one negative imitation. This requires
   three more offsets. Lean checks the finite table for this last
   step. The Python test regenerates the packed numbers.

These bounds allow all Boolean predicates at the indicated offsets.
They do not constrain a method that uses additional facts about real
Rule 30 orbits, a different site or an external clock. They say
nothing about universality of either tag table.

## Reproduce

```sh
make orbit_fast preload_fast
python3 -m research quick_chime 0 5 --twin
python3 -m research quick_chime 1 5 --twin
python3 -m research quick_chime 0 5 --twin --edit 1 0 1
python3 -m unittest discover -s tests -p test_quick_chime.py
lake build Rule30.QuickChimeCount
```

The [executable detector](quick_chime.py) scans the entire column
using integer bit operations. The optional replay uses the native
Rule 30 engine to generate every tick. The proof starts from the
existing physical wave lemmas.

| Lean module | Result |
| --- | --- |
| [Mask](../../../Rule30/QuickChimeMask.lean) and [Phase](../../../Rule30/QuickChimePhase.lean) | Fixed probes and phase recovery |
| [Decode](../../../Rule30/QuickChimeDecode.lean) | All starts on every allowed completion, including gaps |
| [Tag](../../../Rule30/QuickChimeTag.lean) | Actual Queue contacts, both programs, repeated signals and edits |
| [Limit](../../../Rule30/QuickChimeLimit.lean) | Minimum window length and existence of a matching test |
| [Taps](../../../Rule30/QuickChimeTaps.lean) and [Gap](../../../Rule30/QuickChimeGap.lean) | Necessary offsets and the overlapping masks certificate |
| [Count](../../../Rule30/QuickChimeCount.lean) | Minimum fixed sample count at minimum length |
