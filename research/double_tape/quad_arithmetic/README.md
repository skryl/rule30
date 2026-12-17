# Three successive debits on one literal

Two nonempty little-endian byte streams supply X and Y. For the standard
entry state 3 the first stream undergoes three binary subtractions. The
station returns a request `r = min(X,3)`, which controls exactly the last
`r` of the three subtractors on Y. All subtraction words are read modulo
the corresponding register size. The final station label is
`3 − max(r − Y, 0)`. In particular a single fixed detector can report
either `Y ≥ min(X,3)` or `Y + 1 = min(X,3)`.

A byte gets one 80-command payload and takes 9,170 ticks. With X and Y
each encoded in at least one byte, including any leading zero bytes,
the report date is

```
9170 * (bytes_X + bytes_Y) + 6660
```

The last 6,660 ticks are two empty-payload loops. One converts a chosen
subset of labels to a yes/no code. The other delivers it to the common
9,698-cell detector on sites −9698 through −1. It fires precisely at that
date if the code is yes and never otherwise, including after the patch
has run off. The left exterior is the same period-101 background for all
inputs, and the right exterior is blank.

## Digit and byte timing

An issued packet sees a precommand, a 19-bit command holding the literal,
zero or more clock commands 140453, then a fixed map if indicated. The
only variable bit in a digit gate is bit 18 of that literal command.

| Digit | Precommand | Literal for d = 0 | Literal for d = 1 | Clocks | Map in packet order 0–4 | Commands |
|---|---:|---:|---:|---:|---|---:|
| X bit 0 | 434857 | 22123 | 284267 | 3 | 4 1 2 1 0 | 15 |
| Y bit 0 | 456361 | 426600 | 164456 | 1 | 1 2 1 4 0 | 13 |
| Bit 1 of either | 441246 | 142360 | 404504 | 1 | 4 1 1 0 2 | 13 |
| Every higher bit | 448439 | 89853 | 351997 | 5 | identity | 7 |

At a digit gate entered at tick T and packet origin P, read the literal
at tick T+13 and site P−7. Y bit 0 uses the complemented literal. Advance
along the same right-moving ray by 2 ticks (3 for Y bit 0). That gives the
first write. One more tick gives the second and another the complemented
third. The Rule 30 left input of the second write is the first write,
and the left input of the third is the second. Two adjacent cells supply
each intervening OR. The proofs cover every allowed incoming borrow tuple
and both literal values.

Each command takes 13 ticks and moves the packet six sites west. A byte
begins with the station release, giving the packet at tick 195 and site
−92. A ten-command entry map gives the first digit at tick 325 and site
−152. After eight digits the clock padding is 0 commands for the first
X byte, 2 for the first Y byte, and 14 for every continuation byte.
The outgoing decoder cancels this padding. Every byte returns the four
possible live borrow states at the original station. No carry is encoded
in the next byte.

## Causality test

Use X = 2, Y = 1, entry 3, and accept label 2. Ordinary evolution returns
2 from the first bank, writes Y−2 on the third Y pass, and reports at
tick 25,000 for one byte per bank. Invert a single X write immediately
after it occurs. Any of the three writes at any position in any padded
representation of X works. Resume ordinary evolution from the altered
row. The first return changes to 0 or 3. Y is still supplied unchanged,
but its third word changes and the detector stays silent at every tick.
The intervention is a diagnostic experiment. Neither an external edit
nor a verdict is needed to run the ordinary transfer.

The Python example replays the fixed-exterior orbit, including a test
intervention at the third write of the high bit.

```python
from research.double_tape.quad_arithmetic.double_tape_quad_arithmetic import report

p, a = report(2, 1, test=(2,))
assert (a.request, a.word(a.y, "third"), p.hits()) == (2, 255, [25000])
s, b = report(2, 1, test=(2,), edit=(7, 3))
assert p.row == s.row
assert b.request in (0, 3)
assert s.hits(flip=b.flip) == []
```

The replay scans through the 24 closing keys and one extra 404-tick
interval. The Lean statement covers all time. The arithmetic on X
and Y consumes fresh input streams once. The three writes on each
literal do not yet give general storage of a modified register for a
later unbounded sequence of machine instructions.

## Formal checks

Build `lake build Rule30.DoubleTapeQuadCode`. Under
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic` the main
theorems are

* `Byte.send`, `Bank.words`, `Job.execute` and `Job.Trace.values` for the
  actual samples, arithmetic and four-state handoff.
* `Job.sensitive`, `Job.intervention` and `Job.suppress` for a physical
  inversion, its changed Y word and the all-time detector result.
* `Bytes.physical`, `Bytes.pin`, `Bytes.size`, `Bytes.values`,
  `Bytes.exact_time`, `Bytes.marked` and `Bytes.all_edits` for the
  natural-number encoder. Entry states 0 and 3 differ only at site −2.

The moving gate and scan are under `Rule30.Two.Feedback.Five.Triple`.
The Python checks are in `tests/python/double_tape/test_double_tape_quad_arithmetic.py`.
With the fast orbit and inverse helpers built, run
`python3 -m unittest discover -s tests -p 'test_double_tape_quad_arithmetic.py'`.
