# A stationary multiplexer with recurring physical feedback

One Rule 30 trajectory evaluates a three-input selector every eleven
ticks. **There is a 0 followed by a 1 starting in every eight checks.**
On every such pair, a one-cell change to the earlier output or its
inverse reverses both decisions and leaves the gate running.

This holds with an arbitrary upper half-line. The
[geometric feeder](../../../Rule30/DoubleTapeRhythmCounter.lean) puts a
countdown, a signed operand and arbitrarily many free-running binary
digits on the same orbit. The arithmetic and the first gate share
their input cells.

## Initial row

Choose any integer a. Below a, put bit (56+i−a) mod 143 of
`0x85ade5a420fa313a3bdf23c1cdcca43cbe7` at site i. At a through a+8
put **011101001**, the nine bits of 302 starting with its low bit.
All sites from a+9 upward are free.

Let A, B, C be the actual bits at a+9, a+10, a+11 at tick 11j.
Write Q for A if B is 1, and C otherwise.

| Tick | Physical site | Value |
| --- | --- | --- |
| 11j+4 | a+9 | 1−Q |
| 11j+5 | a+8 | Q |
| 11j+6 | a+7 | 1−Q |
| 11j+11 | all i below a+9 | initial row |

The ordinary trajectory supplies the inputs at every check.
[Core.mux](../../../Rule30/DoubleTapeRhythmGate.lean) proves the raw writes
for every j. At least one of a+9 through a+12 changes from one check
to the next. A zero occurs in every three checks, and a one in every
seven. This gives the bound on the next 01.

## How the previous result changes the next one

Use any actual 01 starting at check j. If the four bits a+9 through
a+12 at tick 11j are **0001** in increasing site order, flip the
inverse output at a+9 on tick 11j+4. Otherwise flip the direct
output at a+8 on tick 11j+5.

[Core.feedback](../../../Rule30/DoubleTapeRhythmFeedback.lean) proves that
the two outputs read 10 after this one edit. Both the original
and changed orbit satisfy the entire installation contract again
at tick 11j+11 and continue indefinitely. The trajectory used to
find the 01 needs no intervention. The change tests causation.

The [packed check](../../../Rule30/DoubleTapeRhythmTable.lean) covers all
65,536 extensions through a+24. The first five free bits label 32
states, and the remaining eleven bits index parallel lanes. On
every edge with the same selector result, a positive integer rank
decreases. The [edit check](../../../Rule30/DoubleTapeRhythmEdit.lean)
runs the actual intervening ticks with one changed cell. Even when
the unedited next output is unknown, changing a low by that rule
forces the next output to zero.

## A counter on the same cells

Set a = 175. Put the [signed geometric countdown](../geometric/README.md)
from site 184 upward. This retains its right-side timer and signed
two-bit operation. The separate period-101 growing marker on the
left has been replaced by the stationary gate.

For n the initial geometric count, let p be the direction and
b = u+2v the signed operation input. At checkpoint i ≤ n the count
is n−i. Use ray j for physical site j+t at tick t. At 129280i+24
the two-bit register reads b on rays 185 and 184, low bit first.
At +5911 ray 200 reports i=n. At +5922 the register holds b if
i<n and otherwise contains b+1 or b−1 modulo four.

| Direction | First selector result | Second |
| --- | --- | --- |
| Down | u AND v | NOT u |
| Up | u OR NOT v | (NOT u) AND v |

For each n, changing only site 185 from zero to one on the down
board changes b from 2 to 3. The first 01 becomes 10. On these
two orbits the register differs at every opening, and its value
after the zero write is 1 versus 2. These are theorems
`feeder.read`, `feeder.switch` and `feeder.command`.

## Arbitrarily deep moving registers

For each k, take the rightmost ray r[k] differing between the
initial row and its right-moving frame after 1111·2^k ticks.
[Core.rays](../../../Rule30/DoubleTapeRhythmRays.lean) proves existence
for every k. The [register theorem](../../../Rule30/TransitFrontRegister.lean)
then gives a binary counter. The first k raw digits visit every
assignment exactly once over 2^k samples spaced 1111 ticks apart.
The raw bit order may require decoding to recover the phase.

[Core.compare](../../../Rule30/DoubleTapeRhythmHigh.lean) compares two
evaluations at exactly the same moving rays. The delay is

    T = 1111 · 2^k · d,    d odd and ≤ 25,    T mod 143 = 22.

For every starting check, within eight checks there is an earlier
evaluation at some tick s with the following properties.

* The later evaluation is at s+T on the stationary gate. The earlier
  one is T physical cells farther left, in the periodic material.
  Both use identical helper bits **1001** on the same four moving
  rays. The four-tick inverse selector works with those helpers and
  arbitrary higher inputs.
* On the earlier evaluation the three inputs are **110**, so the
  inverse output is 0. On the later evaluation it is 1. The later
  direct result is 0 followed by 1 and admits the feedback edit.
* The first k raw digits agree between the two frames. Digit k
  differs. All higher-index digits may differ. Copying just the
  earlier first two inputs into the later gate reverses its 01.
  Both this input experiment and the one-output-cell experiment
  preserve the first k digits at every subsequent tick.

Thus no fixed initial segment of these digits suffices to predict
the inverse write on all those same-ray comparisons. The comparison
does not isolate digit k alone. The measurements at s and s+T
have different physical placements. These results leave open a
reusable dispatch that chooses a counter operation at every zero,
and a stationary alarm driven by such a dispatch.

## Replay

```sh
lake build Rule30.DoubleTapeRhythmCounter
python3 -B -m unittest discover -s tests -p 'test_double_tape_rhythm.py'
python3 -B -m research double_tape_rhythm 0 2 --digit 3
```

The example finds carry rays 5519, 5518, 5517, 5514. The two
evaluations start at ticks 11 and 8899, with inputs 110 and 010.
The feedback change at site 183 on tick 8904 reverses the later
pair. The [Python tests](../../../tests/python/double_tape/test_double_tape_rhythm.py) rebuild
both Lean tables, exercise both edit phases and check the arithmetic
on all signed inputs at initial geometric zero.
