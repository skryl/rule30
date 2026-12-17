# Changing the result at an arbitrarily late generated contact

Canto runs on the [Alto](../field_carry_alto/README.md) installation.
The unmodified orbit reports every marked second head of the converted
Chime tag program. On literal input 0001, the stationary reader
encounters a marked pair every fourteen ticks forever. At the kth
such pair, counting from zero, the tag tape has length 64(k+2).

Pick any one of these pairs. Two separate diagnostic orbits change
one physical bit each. Either change leaves the selected pair and its
own mark intact, reverses the very next selector and wait, then
reverses every later selector and wait. The launches stay in place.
All later marks disappear for good.

## The contact

At an identified launch t read a at −8720. If a is high, read b one
tick later at −8722. If a is low, read b three ticks later at −8730.
In either case read the mark at −8728 at the same time as b.
The mark equals a AND b. This version uses a nearer operand site on
the high branch so either physical tap can influence the next launch.

For a high-high at tick u, change either the first tap after reading
at u, or the second tap after reading at u+1. The second reading is
independent of the first edit. At u+5 the next raw selector is the
XNOR of the two edited values, including when both are changed.
The permanent conclusions below apply to either single change.

## Breaking a stationary oscillator

Monitor only the raw bit R at −8720. A loss at t means R(t) differs
from R(t−14). Report a break if t is at least 149235, a loss occurs
at t, and there was no loss on any of the preceding 149221 ticks.

| Orbit | All breaks detected by that test |
| --- | --- |
| Ordinary | None |
| First tap changed | u+1 only |
| Second tap changed | u+3 only |

The ordinary alarm for tag marks and this diagnostic break are
different tests. The break is **caused by a diagnostic edit**. An
ordinary marked head leaves the fourteen-tick rhythm intact. The
construction still needs a mechanism to trigger such an oscillator
loss from an unmodified, unbounded sequence of generated commands.

## What persists

Through the change the three readings needed for each later pair
agree with the cold Mast setting from u+4. By u+18 the whole closed
cold invariant holds. The proof uses the low 26 hot cells. At each
step it keeps the last known cell when a one there masks the unknown
eastern input. The guaranteed width stays at least thirteen until
the cold invariant takes over. This works for every eastern
continuation. The spatial nineteen-bit Mast word normally appears at
−8717 through −8699 six ticks after each stationary high-high launch.
It is absent at all times from u onwards in either single trial.

The one-column phase predicate checks whether an Alto cycle word
ended in the previous 149249 ticks or now. Advance its ending phase
by the elapsed time modulo fourteen. In the stationary regime every
date has such a witness, even while the old cycle changes to the new
one. Each witness gives the correct phase. This is a fixed finite test
on past raw readings. It needs no intervention time or predicted
command count.

On each tick with a phase witness, report a marked tag step if the
phase is 4 and the raw bit one tick ago was high. Earlier, use the
four Ping tests with Alto's extra two samples. The ordinary report
dates are exactly Alto's. A single edit retains exactly the reports
through u+1. The bound also excludes false reports during recovery.

## Proofs and replays

`Canto.generated` reads the actual heads, `Canto.feedback` gives
the local truth table and `Canto.all` covers every generated pair
through both single trials. `Canto.spatial` handles the Mast word.
`Canto.exact`, `Canto.post` and `Canto.onset` describe the complete
temporal traces. `Canto.positive` and `Canto.unbounded` specialize
the result to one fixed tape for arbitrarily late interventions.

Run `python -m research compass_bell_crest_tempo_field_carry_canto 0001 --index 50 --tap second`.
The chosen launch occurs at 2099062. Its mark survives at 2099063,
and the oscillator breaks at 2099065. Omitting `--tap` replays
the unmodified orbit. To check a long recovery interval cheaply,
`python -m research compass_bell_crest_tempo_field_carry_canto '' --prime --tap first --after 10800`
uses a separate early edit on the empty input to reach the high setting.
The replay executes the literal tag program with a queue and samples
one exact Rule 30 light cone.
