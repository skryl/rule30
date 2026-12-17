# Three generated highs reach the same stationary alarm

On input `110`, the original five-rule system appends a one at command
zero, another at command one and a third at command ten. We can follow
each from its first appearance in the queue to its return at the head.
On a single unaltered Rule 30 orbit all three pass the same stationary
`011` detector in a form that can still affect its verdict.

The [six-event theorem](../../../Rule30/BobbinEchoResult.lean) specializes
the [three-cell receiver](../crossing/README.md). Let `T = 306323712`,
or add any nonnegative multiple of 16,777,216 before preparing the
input. This leaves the six observations intact. As before, all data
come from a single finite patch with common periodic and blank exteriors.
The receiver tests sites 0–2 every tick. On 11 it stays silent forever.
On the other three inputs it first fires at `T`.

## Six observations on one orbit

Commands and queue offsets count from zero. Rank `r = i + 1 + k`
identifies the raw tap for offset `k` at launch `i`. A tap with delay
`d` occupies physical site `t − T − d` at tick `t`. Every decoded
symbol in this table is a one. The raw values include a clock mask.

| Event | Meaning | Launch | Offset | Tick | Rank | Delay | Raw |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | First birth | 1 | 2 | 131,328 | 4 | 0 | 1 |
| 2 | Second birth | 2 | 8 | 4,719,360 | 11 | 13 | 1 |
| 3 | First head | 3 | 0 | 4,722,432 | 4 | 0 | 1 |
| 4 | Second head | 10 | 0 | 9,692,928 | 11 | 13 | 1 |
| 5 | Third birth | 11 | 3 | 278,390,528 | 15 | 21 | 0 |
| 6 | Third head | 14 | 0 | 289,400,576 | 15 | 21 | 0 |

[The source check](../../../Rule30/BobbinEchoSource.lean) identifies each
actual appendant, its position and the exact binary parse. The first
and second highs come from the two initial ones. The third comes from
the second high. Reading the first high adds a zero and thereby shifts
the position of the third.

## Which physical changes propagate?

Each row below is a separate diagnostic. Flip only the indicated
physical cell, then continue by ordinary Rule 30. A one means that
the cell at the named later observation changes. The comparison uses
the original dates and coordinates.

| Flip | Event 2 | 3 | 4 | 5 | 6 | First stationary 011 |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1 | 1 | 1 | 1 | 1 | T |
| 2 |  | 0 | 1 | 1 | 1 | T + 13 |
| 3 |  |  | 1 | 1 | 1 | T |
| 4 |  |  |  | 1 | 1 | T + 13 |
| 5 |  |  |  |  | 1 | T + 21 |
| 6 |  |  |  |  |  | T + 21 |

Of the fifteen ordered comparisons, fourteen show influence. Event 2
lies strictly west of the first high's moving ray. Its disturbance
cannot catch that ray. [The column checks](../../../Rule30/BobbinEchoChecks.lean)
prove the effects across different rays. The
[return theorem](../../../Rule30/BobbinEchoRelay.lean) covers every
tick between each birth and its head. A flip on the corresponding ray
anywhere in this interval changes the scheduled head, rules out every
parse with a leading one there and trips the physical detector.

The [phase argument](../../../Rule30/BobbinEchoAlarm.lean) is more
general. On the silent branch, at tick `T + d` the three detector cells
are all ones whenever `d mod 13` is 0, 3 or 8. A changed moving ray at
delay `d` reaches the detector there, changing `111` to `011`.
The two later ranks have precisely such delays. This does not establish
that infinitely many generated highs meet those phases before their
rays cross the detector.

## Two highs together

At launch two the tape is `01000000100`. The two generated ones occupy
offsets 1 and 8 on the same physical row. Clearing the first, second or
both in the source gives first exhaustion at command 19, 14 or 13
respectively. The two physical sites hold 0 and 1. Changing either or
both trips the stationary detector. A change at the eastern site
reaches it first. These
[source](../../../Rule30/BobbinEchoLogical.lean) and
[physical](../../../Rule30/BobbinEchoPair.lean) tests establish
sensitivity at both levels. A diagnostic row need not encode an
alternative valid source run.

The decoded 11 queue grows indefinitely. The proof of physical
dependence covers three generated highs and their actual Rule 30
interactions. The timing of the queue observations still uses the
decoded tape. The comparisons do not prove that the first influence
on the detector passes through every later observation. The moving
ray itself also carries the change directly. Unbounded autonomous
queue control remains open.

## Replay

Run from the repository root.

```sh
python3 -m research.bobbin.echo.bobbin_echo
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_echo.py' -v
lake build Rule30.BobbinEchoResult
```

The [replay](bobbin_echo.py) evolves the exact leading 59 cells, checking
each period used to skip whole cycles. The [tests](../../../tests/python/bobbin/test_bobbin_echo.py)
also check the three clock ranks and source appendant positions.
The finite projection covers all detector windows through `T + 21`.
Infinite silence uses the western wall proof in Lean.
