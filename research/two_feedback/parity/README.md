# A stationary detector sensitive to every Y decision

`Rule30.Two.Feedback.Parity` gives a `Two.Realizes` proof for an
unbounded `X` and a live `Y` in `{0,1}`. At `X` exhaustion the program
checks `Y` once more. Zero halts and a positive value enters an
infinite loop. As usual the first target of DECJZ takes a positive
register and decrements it.

```
testX    DECJZ X testY checkY
testY    DECJZ Y testX refill
refill   INC Y testX
checkY   DECJZ Y sink stop
sink     DECJZ Y sink sink
stop     HALT
```

The left tape is independent of `Y`. It consists of 44 equal clock
commands per unit of `X`, pulled back from an alternating left wall.
The initial finite patch has `3168 X + 102` sites, left period `10`
ordered outwards and a blank right tail. It starts at `−2904 X`.

At pass `n`, let `c = 264 (X−n)` and `t = 572 n`. Site `c−3` tests X
zero and `c+82` holds Y. At `t+3` sites `c+71` to `c+73` have values
`1,0,Y`. The Rule 30 gate at `c+72` one tick later therefore computes
`Y=0`. When X is positive, **the same output becomes the next Y**.
`Ready.wire` proves the transfer for both ordinary evolution and the
comparison with that one output complemented. Both give a complete
legal packet at the next launch.

A fixed word of 137 sites at `−64..72` has packed value
`0x1c94c45ffcb049e330aaaaaaaaaaaaaaaaa` (low bit at site `−64`). The
only possible hit is tick `572 X + 4`, precisely when initial Y equals
X modulo two. At any one of the `X` preceding decisions, complementing
that single output reverses whether the fixed word **ever** appears.
`Parity.correct` proves the equivalence with source halting and
`Parity.sensitive` proves the reversal. The ordinary simulation runs
without edits.

`TwoFeedbackWall` excludes premature hits for arbitrary right data. A
pair of equal neighboring sites in the clock moves into the detector's
alternating section. The last four turns use finite checks instead.
`TwoFeedbackAlarm` proves uniqueness through the terminal gate and
rules out all later copies by a permanently high site at 5 after 27
more ticks. `TwoFeedbackParityInput` proves the common alternating
tail from an explicit bound on inverse clock growth. The bound and
pinning argument are compatible with the general finite deadline for
alternating tails. This is a bounded-time family with no general
program compiler.

```
python -m research two_feedback_parity 6 0
python -m research two_feedback_parity 6 0 --edit 4
python -m unittest discover -s tests -p test_two_feedback_parity.py
```
