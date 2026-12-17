# Needle

[Follow the miss](https://rule30.computer/#circuits?demo=growth&mode=qneedle&t=82) ·
[Read the generated one](https://rule30.computer/#circuits?demo=growth&mode=qneedle&t=118) ·
[Try all six edits](https://rule30.computer/#circuits?demo=growth&mode=qneedle&t=1065)

A stationary period-13 oscillator detects the first occupied mark of the
cyclic program `(01, ε)` on all seven tapes of length at most two. The
marked phase is 1. The case `10` has an actual failed visit before a
generated hit. The singleton `1` keeps writing forever without a break.

## Installation

Take the ordinary period-533 western wall through site 0 and zeros from
site 52 eastward. Pack `0x56064efbafa9c` at sites 1 through 51 with bit 0
at site 1. Replace the three zero bits at sites 44, 42 and 40 by the
following pins.

| Input | 44 | 42 | 40 |
| --- | --- | --- | --- |
| Empty | 0 | 1 | 1 |
| Singleton a | a | 0 | 1 |
| Pair ab | a | b | 0 |

The same fixed bit pattern serves all inputs. It was selected offline
by searching for a short moving header with suitable taps, then testing
random spacers for agreement and sensitivity. This search used the
whole finite input class. Loading an input copies just the three pins.
The installer makes no source transitions, computes no delays, and
uses no inverse strip. Rule 30 then runs autonomously.

The binary Queue header `01` starts at site 50. The clock has period
2 in the right-moving frame. Observer metadata include the fixed shape
`[2,0]` and initial binary age of the tape. These are used to prove
command locations. Reading the oscillator requires neither.

## Fixed receiver

Sites −3 through 0 follow the period-13 phase word, including a tick
`1110` every thirteen updates. A first loss at site 0 replaces `0011`
by `0010`. A reader can simply look for `0010` at these four sites on
every tick. Equivalently it can check whether site 0 ever differs from
its value thirteen ticks earlier.

| Tape | First occupied mark | Failed port trial | First loss | Lock |
| --- | ---: | ---: | ---: | ---: |
| Empty | — | — | — | 156 |
| 0 | — | — | — | 208 |
| 1 | — | — | — | 403 |
| 00 | — | — | — | 364 |
| 01 | 6 | 303 | 311 | — |
| 11 | 82 | 485 | 493 | — |
| 10 | 118 | 1057 | 1065 | — |

The five-site port at sites 4 through 8 passes 22, 36 and 80 successive
trials on the three positives. Every negative enters a closed eleven-bit
prefix set that protects the oscillator against any later eastern
continuation. The lock dates are sufficient certificates of closure.

## Physical checks

On `10` the tape evolves as `10 → 001 → 01 → 1`. At ticks 0, 82, 94
and 118 the four command heads are at sites 44, 124, 135 and 155 with
literal values 1, 0, 0 and 1. Flipping any **one** of those four cells
at its indicated time prevents every future loss. The same holds for
the generated head's moving ray at sites 119 and 131 on ticks 82 and 94.
In each of these six histories there is no occupied-mark parse at tick
118, even allowing any candidate command number and tail. The first
three head edits leave a high band incompatible with all sixteen
residues at precision four. The remaining three use a rightmost tap
discrepancy. On `01` and `11` changing the marked heads at sites 48
and 124 on ticks 6 and 82 likewise vetoes the alarm permanently.

On `1` the repeated source cycle is `1 → 01 → 1`. A miss can have a
literal **high** tap. On tick 42 site 84 is high even though the head
symbol is zero. Changing that single site to low causes the first loss
at tick 649. These diagnostic edits run on separate copies. Edited
rows need not encode valid alternate cyclic tag computations.

## Check

Import `Rule30.WatchHeadCanalNeedleResult`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle`.
Theorems `result`, `correct`, `physical`, `succession`, `firstMark`,
`fullChain`, `counterfactual` and `ongoing` cover the receiver, simulation,
edits and unbounded negative run.

```sh
python -m research watch_head_canal_needle --edits
python -m unittest test_watch_head_canal_needle
```

The Python replay evolves a complete past light cone at ordinary
single-tick resolution. A negative run stops at a certified lock.

The construction is finite in its input domain. It leaves open an
unbounded family of generated positive launches and a general
Queue-to-oscillator interface. The edit results establish sensitivity
to these particular command cells. They do not establish that all
information reaching the oscillator travels through those cells.
