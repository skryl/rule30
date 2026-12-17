# From raw cells to the five-state controller

`Rule30.TwoFiveGateTap` is the import for this group of results. The
names below are in `Rule30.Two.Feedback.Five`.

## Exactly which three-cell questions survive?

Write `u = x[0]+2 x[1]+4 x[2]`. The question `f(u)` must be answered
for **every** right continuation from site 3 on. A common left tape can
depend on the question. The observer may inspect the entire row after
two ticks, so it can use every future cell as well. This is
`Classes.Robust f`.

`Classes.arbitrary` proves that this is possible, for any output type,
exactly when

```
f(2) = f(6)
f(3) = f(5) = f(7)
f(1) = f(3) or f(1) = f(2).
```

The upper bound uses pairs of infinite inputs which agree on the
entire second row, with tails of period three. The last left cell
determines which extra collision is forced. Each of the two maximal
four-class partitions is attainable by reading five cells at tick 2.
That last statement uses a decoder on the observation window.

For Boolean answers the overlap of the two families gives
`16 + 16 − 8 = 24` possible truth tables. All 24 have a stronger
realization. Each question becomes **one physical cell** in 2 to 9
ticks. The command simultaneously shields the remaining left tape
against all data. `Classes.exact_set` checks the whole catalogue and
`Classes.fire` proves the single-cell transition. Table bits use the
index `u` above. For instance `0xb8` selects `x[0]` when `x[1]` is set,
and `x[2]` otherwise. Mask `0x01` tests all three sites for zero.
Parity and the middle bit alone are impossible under these hypotheses.
A fourth fixed guard on the right, an encoded packet, or observing an
earlier tick changes the problem.

`Classes.exact_alarm` proves that the same 24 questions are exactly the
ones available with the stationary detector and our raw gates. For
each question a single left tape works for every input. The detector
fires at tick 2,983,348 iff the answer is true, and at no other tick.
The common date includes a deliberately generous guard. With the
identity device the detector tests the complement of a gate output,
so the construction uses the complementary mask.

## Physical transfer

* `Receiver.jump` converts the raw bit at site zero into packet 0 or 4
  using five 13-tick turns, with words 207442, 278445, 140453, 140453,
  140453. It requires no knowledge of any cell to the right.
* `Receiver.transfer` accommodates a bit formed at an arbitrary tick
  `t` by adding at most 12 one-tick shifts, then the same five turns.
  Its precondition is the controller strictly to the left of the bit
  on that row. It requires no particular earlier history.
* `Handoff.rewind` pulls the quiet detector strip back through an
  arbitrary arrival history. `Handoff.pulse` and `Handoff.exterior`
  give the all-time alarm and the alternating far-left exterior.
  `Handoff.resumed` allows a changed computation from an intermediate
  row whose far left is preserved.
* `Classes.pulse` routes the actual bit through any `Device`, including
  compositions of arbitrary five-state maps. `Classes.edited` proves
  the corresponding result after toggling just this cell once.

## A stationary source of fresh inputs

With 681 in the eleven sites just to the left of zero (low bit first),
the right subsystem has the packed update

```
z' = H^11((z << 11) | 681)
H(v) = v XOR ((v >> 1) OR (v >> 2)).
```

`Meter.one` shields arbitrary future commands and computes
`next[0] = !current[0] AND test(current[1..9])`. The address of the
output stays fixed. `Meter.initial` realizes every iterate with a
fixed period-143 left exterior and a seven-cell suffix. The initial
right side is arbitrary. By `Meter.through`, replacing that left tape
with a controller for a chosen number of turns preserves the same
right subsystem at the chosen strobe. The finite controller can then
consume either site zero or any of the 24 questions on sites 0 through
2. For example, changing site 64 alone on a blank input reverses the
value of site zero after 26 turns. `Meter.remote_pulse` carries this
difference through to the stationary alarm.

The strobe number, gate and continuation are supplied at compilation
time. No data bits, predicted gate results or counter histories enter
the left tape. The infinite feeder is autonomous. Extracting an answer
this way consumes a finite prepared controller. Repeated adaptive
queries by an unbounded two-counter program remain open.

## Reproduction

```sh
lake build Rule30.TwoFiveGateTap
python3 -m unittest discover -s tests -p 'test_two_five_receiver.py'
```

```python
from research.two.five_receiver.two_five_receiver import program, replay

p = program(26)
assert replay(p, 0).hits == ()
assert replay(p, 1 << 64).hits == (13*p.turns+4,)

q = program(0, 0xb8, maps=[(4, 3, 2, 1, 0)])
assert replay(q, 3).hits == (13*q.turns+4,)
assert replay(q, 3, edit=True).hits == ()
```

The executable chooses a shorter guard by checking the entire early
negative detector strip before supplying data. It replays one
uninterrupted Rule 30 cone through 23 ticks after the alarm date.
The Lean all-time result uses the uniform delay of 2048 times the
number of pre-guard turns.
