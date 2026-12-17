# Growing signed walks with one stationary test per generation

[Rise.construction](../../../Rule30/CompassBellCrestRise.lean) handles every
finite signed walk, including the empty walk. It uses one fixed
six-phase cyclic tag program and a fixed Rule 30 detector. Watch
**01 at sites 0 and 1 on every ordinary tick** starting at tick zero.
If the first marked pass is d, the first alarm occurs at
**400d + 301**. If there is no such pass there is no alarm.

At one fixed input length the first mark can occur in many different
generated passes, and another input of that length stays silent
while its queue grows exponentially forever. The number of possible
first reporting passes at one length is unbounded across lengths.
The installer supplies the binary digits of two initial populations
separately. Rule 30 compares them. No winning digit, command number
or first reporting time enters the encoding.

This is a decidable nonregular family on a specified input grammar.
The construction does not cover arbitrary initial tapes of that
program. Its comparisons are finite and prepared in advance.
The passive frame reader performs external arithmetic. There is
no universality conclusion.

## A cyclic tag program that keeps growing

Encode a one as U = 100 and a zero as D = 010. End every input with
E = 001000. The command phase starts at zero. Append the specified
word on a one and append nothing on a zero. A one read at phase 5
is marked.

| Phase | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Appendant | UU | DDD | E | UUU | DD | Empty |

A pass consumes the tape present at its start. Before the first
mark every pass starts in phase zero. The body contains steps U or
D, followed by E. Step positions alternate between phase 0 and
phase 3. Each step writes two or three copies of itself. E either
writes itself and finishes at phase zero, or marks at its one.
[The exact source command](../../../Rule30/CompassBellCrestRiseCommand.lean)
has index equal to the cumulative length of all earlier passes
plus the current length minus four. Numbering begins at zero.

For a step word w write z for the number of U steps minus the
number of D steps. E marks exactly when z is odd. Each unmarked
pass generates a new word of weight 5z/2.
[The local identity](../../../Rule30/CompassBellCrestRiseBase.lean) behind
this rule also holds on every prefix. If the prefix has weight r,
its descendants have signed weight floor(5r/2), including when
r is negative.

Let m and n be the two original populations. On every live pass d
the weight of the body is

    5^d (floor(m / 2^d) − floor(n / 2^d)).

The low d digits of m and n agree. The next pair disagrees exactly
on a marked pass. [RiseLive](../../../Rule30/CompassBellCrestRiseLive.lean)
proves the equivalence with every actual pass through the first
report. The body on a live pass d has between 2^d and 3^d times
its original number of steps.

## Physical schedule

For a walk of length N, write the two counts in
k = 1 + floor(log₂(max(1,N))) bits, least significant first.
Install these k operand pairs in [Dial](../crest_dial/README.md).
The left controller encodes one operand by a NAND input and the
other by the position of an inversion. An independent archive on
the right holds the whole original cyclic tag tape. The two fixed
periods are 155 and 2. The finite patch has **957 + 6200k + 6N cells**.

One source pass corresponds to 400 ordinary ticks. For any live
d < k and the d-th digit b of n, at tick 400d + 300 − 4b sites
2 and −1 hold the digits of m and n respectively. On every live
pass, **including all passes after the comparison list ends**,
[Rise.gate](../../../Rule30/CompassBellCrestRisePowers.lean) proves that
site 2 at tick 400d + 300 equals the mark bit of that pass.
The stationary pair reports on the next tick exactly for a one.
All earlier ticks, through the initialization and NAND operations,
are covered.

| Walk | First marked generation | First marked command | First alarm |
|---|---:|---:|---:|
| `11111000` | 1 | 89 | 701 |
| `11111100` | 2 | 245 | 1,101 |
| `11111111` | 3 | 629 | 1,501 |
| `11110000` | Never | Never | Never |

All four patches have 25,805 cells.
[Rise.range](../../../Rule30/CompassBellCrestRiseLate.lean) proves the
general version. Among words of length 2n one may take n + 2^j
ones and n − 2^j zeros, for any 2^j ≤ n. The first mark is in
generation j+1. Equal populations give permanent silence.

For every depth d ≥ 1, compare all ones of length 2^d with the
word having half ones then half zeros. At tick 400d + 300, a
**separate intervention** changing only site 2 suppresses the
positive report forever, or forces a report on the silent branch
one tick later. [Rise.twoWays](../../../Rule30/CompassBellCrestRisePowers.lean)
uses the full archived rows. The main theorem has no interventions.

## Reading a live frame

At tick 400d a finite observer can recover the original input and
the pass number. A symmetric window of radius 16 + 2(3N + 6) + 2000d
suffices. A shorter window gives the same frame or no answer.
Each padded frame has (3N + 6)9^d slots. This exponential output
size is a cost of the passive reader. Its computation never controls
the alarm.

[The direct slot proof](../../../Rule30/CompassBellCrestRiseFrame.lean)
uses a single base-nine path. Read the root bit with its phase and
signed prefix rank r. A zero or gap gives only gaps. For a one,
generate the indicated local appendant with starting rank
floor(5r/2) and starting phase determined by that rank's parity.
Follow one digit to the selected child, updating the rank from
the earlier bits of this appendant only. This reads a single
requested cell without generating the previous frames.

[Nonregularity](../../../Rule30/CompassBellCrestRiseSeparate.lean) holds
even after reserving any specified number h of unmarked passes.
Consider m·2^h ones followed by n·2^h zeros. Different m values
are distinguished by choosing n to match one of them. This
excludes a finite automaton on the literal cyclic tag tapes, even
if its answers outside this grammar are arbitrary.

## Independent replay

```sh
lake build Rule30.CompassBellCrestRiseSeparate
python -m research compass_bell_crest_rise 11111100 --backend python
python -m research compass_bell_crest_rise 11111111 --diagnostic
python -m research compass_bell_crest_rise 11110000 --diagnostic
python -m unittest discover -s tests -p test_compass_bell_crest_rise.py
```

The replay checks physical cells against direct queue passes,
the recovered frame against direct padded evaluation and each
diagnostic against a separate edited orbit. Use small depths when
reading whole padded frames. The infinite conclusions and general
bounds are proved in Lean.
