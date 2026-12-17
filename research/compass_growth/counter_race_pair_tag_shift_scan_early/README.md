# Empty one update after the last generated pop

The [shift table](../counter_race_pair_tag_shift/README.md)
now has a simultaneous report on the **first row with no pending
items**. Read the word **000010011 at sites 6 through 14** on
every tick starting at zero. It first occurs one update after the
last pop, nine ticks before the next command opening. The orbit
with an extra zero never produces this word.

A separate two-cell test admits a new one ahead of the pending
zero, even at the last command. The next row then holds 010 and
the computation continues forever. A one-cell change on its own
vetoes the immediate alarm.

## Unedited runs

Use the same prepared board, table (10, 10, ε, 10), and period-143
western and blank eastern exteriors. Let b = 13(n+1)−2. Start
with 2b copies of 10, optionally inserting one zero after
2(13(k+1)−2) pairs for some 0 ≤ k ≤ n.

The first and second commands of each pair are still marked
by the five sites 3 through 7 at ticks 11i and 11i+1. The
complement of site 8 gives each pending head. The six-site
test in the original result reports at the next command opening.
Here the source relation uses the nine-site word in its place.

| Orbit | Last nonempty command | First alarm |
|---|---:|---:|
| Unmarked | 8b−1 at tick 44b−10 | 44b−9 |
| Extra zero | Continues indefinitely | Never |

The proof excludes false alarms on every intervening row. At
the final report the incoming eastern packet forces sites 13
and 14 high. Until then its periodic prefix and the allowable
phases rule out the report. On the continuing orbit a separate
short strip covers the western arrival. The subsequent closed
set of nine-cell words excludes the report forever. The existing
one-cell switch at site 11 after the marker restores the earlier
report when lowered, and permanently suppresses it when raised
on the opposite orbit.

## An admission at any second command

On a separate copy of the terminating orbit pick 0 ≤ i < 4b.
At tick 11i+1 both physical copies of the complemented head,
sites 8 and 10, are high. Lower both at once. The altered row
represents a one inserted **in front of** the pending zero.
The old zero remains in the queue and is consumed ten ticks
later. No further edits occur.

Put a = 2b−⌊(i+1)/2⌋. Each second command has program phase
1 or 3. On a one, either phase writes 10.

| Measurement | Ordinary | Admitted |
|---|---|---|
| Tape before pop | 0(10)ᵃ | 10(10)ᵃ |
| Appendant | ε | 10 |
| Tape one tick later | (10)ᵃ | 0(10)ᵃ⁺¹ |
| Sites 8 and 11 one tick later | 00 | 11 |

The two next rows differ **only** at 8 and 11. The altered
nine-bit word at 6 through 14, low bit first, has integer value
180 or 436. Both enter the closed set. The identical stationary
clock continues, every later head agrees with the ordinary FIFO
from the altered queue, and the detector stays dark. Both
outcomes use the same Lean `Simulation`.

The [one-row command scan](../counter_race_pair_tag_shift_scan/README.md)
counts the other pairs on either row. If the second opening
reads one and site 7 is high, prepend 10 to its ordinary return
value. This distinguishes the two-copy test from the ordinary
shift, where site 7 is low at the first shifted one. The
refinement preserves every previous command scan in its proved
domain.

On the row after any second command of an unmarked run, find
the first discrepancy x from R(0,x) starting at site 12 as
in the original scan. Then read ⌊(x−8)/11⌋ pairs, plus one
pair if site 8 is high, and prepend zero if site 11 is high.
All sites used to find x are unchanged by the admission.
These two measurements verify the entire input and output of
the chosen pop, including all pending generated pairs.

## The last opportunity

For n = 0 the phase-0 write at tick 462 emits the last pair.
Tick 473 consumes its one. Tick 474 finds its zero still
pending. Words here cover sites 3 through 14 in increasing order.

| Tick | Ordinary | Admitted |
|---|---|---|
| 474 | 001111011010 | 001110001010 |
| 475 | 111000010011 | 111001011011 |

The ordinary tape changes from 0 to empty. The altered tape
changes from 10 to 010. Tick 484 on the altered run consumes
the original pending zero from the write at 462. Ticks 485
and 495 consume the two new items written at 474.

In a **separate one-site experiment**, lowering site 10 alone
at 474 makes site 11 high on the next row, vetoing the alarm.
This veto holds at the corresponding command for all n. The
permanent continuation theorem uses **both copies**. The
original site-11 intervention after the extra zero remains
a one-cell test with an exact opposite future.

## Scope and verification

The admissions are diagnostic perturbations. The ordinary
terminating and continuing simulations require no intervention.
The scans check the queue at the selected pop. They have no
role in steering the evolution or testing the alarm. The
construction still compresses a run of identical pairs. An
arbitrary payload and a mechanism for repeated independent
admissions driven by generated items remain open.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftScanEarlyResult
python3 -m research compass_growth_counter_race_pair_tag_shift_scan_early 0
python3 -m research compass_growth_counter_race_pair_tag_shift_scan_early 0 --marker 0
python3 -m research compass_growth_counter_race_pair_tag_shift_scan_early 0 --admit 43
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_scan_early.py'
```

The [proof entry point](../../../Rule30/CompassGrowthCounterRacePairTagShiftScanEarlyResult.lean)
uses namespace
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag.Shift.Scan.Early`.

| Theorems | Checked property |
|---|---|
| `unmarked`, `marked`, `handoff`, `realization` | Every raw tick and both unedited simulations |
| `change_two`, `propagate`, `next_two`, `veto` | Exact supports and one-copy veto |
| `persistent`, `repaired`, `one_more`, `observed`, `suffix` | Closed invariant, natural clock, new writes and continuing simulation |
| `incoming_dry`, `incoming_wet`, `outputs` | Full queues around the pop |
| `provenance`, `last_zero`, `last_scan`, `last_choice` | Last generated item and both outcomes |
