# A moving intervention with a permanent effect

Arco reads the same fixed Coda row with margin 1. It uses the same
handoff from site −8720 as Trill. The moving reader uses a different
choice of cells so that either tap of any positive moving test can
change every later return.

Begin at site 8081 and use Trill's movement rule. After the first 15
ticks, check the word at the current site x minus offsets 1, 2, 3,
6 and 8. There are three launch words.

| Word | Selector site | Proven time within the cycle |
| --- | --- | --- |
| 00111 | x | 0 |
| 10101 | x | 11 |
| 10110 | x+1 | 15 |

When the selector is high, wait one tick. Read the operand at x and
the mark at x−2. When the selector is low, wait three ticks. Read the
operand at x and the mark at x−32.

Only the third word is counted in the initial cycle. All three count
in each later cycle. This supplies the live command pairs starting
at turn 6m+2 after the last stationary pair. The first word in every
full cycle reads two consecutive cells of the same source queue.
At that observation in cycle k+1 the source tape has length 64(k+2).

## Two independent tap interventions

Suppose the generated high operand is marked. At any such moving
test, the selector and operand are two ones at one site on successive
ticks. Toggle either bit after sampling it. The first edit preserves
the second raw one. The controller sees an unchanged high-high pair
and mark. No further writes are made.

Within ten ticks the physical trajectory enters the other permanent
marker phase. Every subsequent launch and cursor movement occurs at
its original time. Every subsequent selector is complemented, each
one-tick wait becomes three and vice versa, and the operand stream
is unchanged. All later marks disappear.

This is a diagnostic of one attempted write in the positive phase.
The theorem does not address a double write, restoration from the low
phase, or general updates to a tag queue. The moving code does not
implement the stationary Queue windows.

The principal results are Arco.live, Arco.growth, Arco.response and
Arco.inhibit. The replay runs Rule 30 through the single-column
handoff, saves the actual light cone there, and directly advances the
unedited and two edited copies. Try
`python -m research compass_bell_crest_tempo_field_carry_arco 0001 --cycles 21 --edit 13`.
The smaller `'' --switch --edit 0` example first changes a stationary
tap on the empty input to enter the same positive phase.
