# One physical stop branch with an arbitrary Latch continuation

[Chant](../chant/README.md) connected a repeated singleton computation to a
stationary two-cell Rule 30 alarm. Both alternatives bypassed the interpreter.
Here the unreported alternative **runs the full eight-phase Latch interpreter**,
with a finite program and two counters of the user's choice.

This is a one-sided result. The active alternative chooses an immediate
stop. The other alternative runs the program and the stationary detector
stays silent even if that program later halts. In fact
[`loss`](../../../Rule30/CopperCadenceResult.lean) identifies this exact failure
case. The new board has no all-time stationary halting criterion for
the general computation.

## The source

Write `X(0) = 10000000`, `X(1) = 01000000`, and concatenate these records
for longer words. For any `n ≥ 0` set `K = 40(n+1)+10`. Use the same eight
Latch rules throughout. Input to the physical encoder is a bit `b` and word
`z`. The initial source tapes are

```
b=1    X(0)
b=0    X(0) 1 0^(K−9) X(0z) 000000
```

On the second tape the only highs before command K are at 0 and 8.
They both write `A = 001000000000`. At K the tape in phase two is
`X(0z) 000000 A A`. The records copy via phases two and three. The six
blanks line up the two high bits of `A A` with phases two and six.
The first emits `X(0)` and the second emits nothing. At command

```
J = K + 8 (length(z) + 1) + 30
```

we have the ordinary phase-zero Latch start `X(0z0)`. Every later source
configuration is exactly the corresponding configuration of that original
interpreter. No triple of highs at spacings 10 and 10 begins before J,
even across the changeover. The fixed interpreter words have both outside
zeros. Removing them gives an effective `z` for every two-counter instance.

## What the local physics sees

A finite patch between fixed periodic backgrounds carries the eight
appendants followed by `1^n 0 z 1`. The marker is literal physical data.
The original table lookup ends before the marker. The branch is readable
from one calibrated initial ray. The full deterministic moving parse, its
unique next step and the exact resumed interpreter run are proved on these
same unedited boards. That parse still uses unbounded work.

The two initial ages differ by an odd multiple of `2^(K+1)`. Hence the
complete rows at the prepared strike differ in one cell. In the stop run
this cell is the actual middle high of a regenerated triple. The altered
row rejects every high parse at the selected launch under the stop reader.
All `n+1` earlier complete triples have three literal moving highs and miss
the station. One tick after contact a local inversion gives a standard
westbound sender. The first stationary `01` arrives during the third high,
before the alternative has finished even its first write. The two runs
agree everywhere at and west of column 41 through the tick after contact.

The strike date and port depend on the payload, `n` and the length of
`z`. They are independent of its contents and of `b`. The receiver tests
one selected high, with no local check of the other two. The physical
alarm reports exactly `b=1`. Eventual 40-command repetition is equivalent
to `b=1` or halting of the supplied continuation. This board does not
pick up future copies after ignoring the prepared opportunity.

## Verification

- [Source transfer](../../../Rule30/CopperCadenceSource.lean),
  [cross-boundary exclusion](../../../Rule30/CopperCadenceAlignment.lean),
  [recurrence](../../../Rule30/CopperCadenceResume.lean) and
  [the interpreter instance](../../../Rule30/CopperCadenceInterpreter.lean).
- [Stored marker](../../../Rule30/CopperCadenceDeck.lean),
  [one-cell difference](../../../Rule30/CopperCadenceOrigin.lean),
  [recovery](../../../Rule30/CopperCadenceProgram.lean) and
  [moving simulation](../../../Rule30/CopperCadenceClock.lean).
- [Sender](../../../Rule30/CopperCadenceSignal.lean),
  [timing](../../../Rule30/CopperCadenceTime.lean),
  [silence and veto](../../../Rule30/CopperCadenceQuiet.lean) and
  [combined theorems](../../../Rule30/CopperCadenceResult.lean).

```sh
lake build Rule30.CopperCadenceResult
python3 -m unittest discover -s tests -p test_copper_cadence.py
```

The Python tests replay ordinary cyclic-tag commands and finite contact
neighborhoods. For payload `010` and `n=0`, both `z=000` and `z=010`
resume at 112. The former has third highs at 322, 332, 372 and 412.
The latter has none in the tested interval. Neither activates the receiver.
The infinite claims and full preparation use the Lean proofs.
