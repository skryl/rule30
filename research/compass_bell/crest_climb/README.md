# A growing cyclic tag alarm for every input tape

[Climb.certificate](../../../Rule30/CompassBellCrestClimb.lean) covers **all
finite binary tapes** of one fixed 14-phase program, including the
empty tape. Watch for **01 at sites 0 and 1 at every ordinary tick**,
beginning at zero. It occurs exactly when the program reaches a
one at phase 10. The first occurrence belongs to the interval of
the first marked generation.

The language on raw input tapes is nonregular. Some inputs grow
exponentially for arbitrarily many passes before a first mark.
Others of the same length grow exponentially forever without
marking. The program still has a decidable marked language. Its
installer projects the raw input into a finite list of operand
pairs and the physical Rule 30 register compares them. The passive
frame display does external work. The result covers one table
and does not establish universality.

## Input and table

Commands start at phase zero. Advance phase modulo 14 on every
consumed bit. On a one append the word in the following table.
A zero consumes one command without appending. A pass consumes
the entire tape that was present at its start.

| Phase | Appendant |
|---|---|
| 0 | UU |
| 1 | DDD |
| 3 | E |
| 7 | UUU |
| 8 | DD |
| Every other phase | Empty |

U denotes 1000000, D denotes 0100000, and E denotes 00010000000000.
No token grammar is imposed on the initial tape. The first generated
tape is a concatenation of tokens, obtained by looking only at
the positions of the original ones. Let q be the raw tape length
modulo 14, the starting phase of this generated tape.

## Preparing independent comparisons

Every comparison line begins with a silent pair 00. The first
line then has one pair for each raw one at phase 3 or 10. Its
first bit is the high phase bit and its second bit is zero.

If q is nonzero modulo seven, the second line is obtained by
the same rule on the token projection. All later lines need only
00. The three one positions 0, 1 and 3 modulo seven have six
distinct nonzero ordered differences. Any nonzero offset admits
at most one source and destination pair. The destination's next
copy therefore cannot score or write again at that offset.
[ClimbOffset](../../../Rule30/CompassBellCrestClimbOffset.lean) proves
this even when the phase changes by seven.

Otherwise write p = q/7. If the projected word has no E,
all remaining lines are 00. If it does have E, split at all
occurrences of E, allowing empty pieces.

    A E X₁ E X₂ E ... E Xₖ E B

For each piece X write U(X) and D(X) for its two populations.
The first pair of operands is

    m = 5 U(A) + p + 2 U(B)
    n = 5 D(A)     + 2 D(B).

Every interior piece Xᵢ contributes the further pair
(U(Xᵢ), D(Xᵢ)). Line j + 1 contains, after its silent pair,
bit j of both operands of every pair in order, low bits first.
The installer never searches for the first different digit.

Why do the two end pieces belong together? For each pair let
z be the first operand minus the second. An odd score at the
first failing coordinate is exactly the condition for a marked
delimiter. Every complete silent pass multiplies **each** score
by 5/2. For an interior piece this follows from the alternating
two- and three-copy rule. For the ends let a and b be their
signed populations and p' the next starting phase divided by
seven. On a silent pass the ends become (5a+p)/2 and (5b−p')/2.
In the new exterior score 5a'+p'+2b' the two p' terms cancel.
[ClimbBody](../../../Rule30/CompassBellCrestClimbBody.lean) proves the
identity. Consequently before pass j + 1 the score is

    5^j (floor(m / 2^j) − floor(n / 2^j))

whenever all previous lines agree. Its parity detects a mismatch
of the current digits. [ClimbSchedule](../../../Rule30/CompassBellCrestClimbSchedule.lean)
links every line to the actual unpadded tape and its current phase.

## Rule 30 resources and timing

For a tape of length N let H be the bit length of 15N + 1.
Install H + 1 lines. All operands fit within H bits, so any
later line is silent. The [Series](../../../Rule30/CompassBellCrestSeries.lean)
construction groups comparisons in [Dial](../crest_dial/README.md)
and measures a live pass from its current frame. A live pass
has one comparison plus one per current one at phase 3 or 10.
Each comparison uses 400 ordinary ticks. With K installed pairs,
the periods are 155 and 2 and the finite patch has

    945 + 6200 K + 2 N cells,    K ≤ (H + 1) (1 + 3 N).

If the first differing pair has zero-based index i, the **first**
stationary report is at tick 400i + 301. No timer or frame
decoder is used to recognize the report. After i comparisons a
live pass boundary admits a passive readout from a centered window
of radius 16 + 2N + 2000i. The reader recovers the archived input
and age, identifies the pass by its line lengths, then externally
evaluates the earlier padded passes. Its full output size on pass
d is max(1,N)·21^d.

## Late first reports

Take E followed by a signed walk and then another E. Write 1 for U
and 0 for D in this example. Each live pass takes three comparisons.
[ClimbLate](../../../Rule30/CompassBellCrestClimbLate.lean) transfers the
growing walk theorem from [Rise](../crest_rise/README.md).
All four examples below have 84 input bits, 36 installed pairs and
224,313 patch cells.

| Walk | First marked pass | First marked command | First 01 |
|---|---:|---:|---:|
| 11111000 | 1 | 234 | 2,301 |
| 11111100 | 2 | 612 | 3,501 |
| 11111111 | 3 | 1,522 | 4,701 |
| 11110000 | Never | Never | Never |

For each h, take walks with m·2^h up steps and n·2^h down
steps. Their first h passes are silent. They eventually mark
exactly when m differs from n. A suffix with n chosen to equal
one of two different m values distinguishes their prefixes.
[ClimbSeparate](../../../Rule30/CompassBellCrestClimbSeparate.lean)
applies this argument to both the source language and the
physical alarm as a predicate on literal input tapes.

## Independent replay

```sh
lake build Rule30.CompassBellCrestClimbSeparate
python -m research compass_bell_crest_climb --backend python
python -m research compass_bell_crest_climb 100 --backend python
python -m unittest discover -s tests -p test_compass_bell_crest_climb.py
```

The replay compares literal source commands with the uninterrupted
Rule 30 trajectory, checks both operands and the output at each
live installed gate, and recovers a frame from a physical window.
The tests include every tape through length 14 and additional
longer tapes. The infinite statements are Lean theorems.
