# Geometric zero launches a signed byte update

[Byte.machine.run](../../../Rule30/DoubleTapeBytePair.lean) puts two arbitrary
natural numbers, a direction and eight independent data bits on one
Rule 30 row. For inputs `l,n`, checkpoint m has magnitudes `l+m,n−m`
for every `m ≤ n`. Cell 200 is the stationary left nonzero test. The
moving ray 200 one tick after the checkpoint is the right zero flag.

The opening byte B is read in full at the checkpoint. When the right
magnitude is positive, the closing byte equals B. At the first zero it
is B + 1 or B − 1 modulo 256, selected by the direction. The closing
bits are **staggered** across six different times.

| Weight | Ray | Closing delay |
| --- | ---: | ---: |
| 1 | 186 | 11 |
| 2 | 183 | 11 |
| 4 | 180 | 11 |
| 8 | 168 | 19 |
| 16 | 148 | 30 |
| 32 | 128 | 42 |
| 64 | 116 | 49 |
| 128 | 94 | 62 |

At tick t, ray j means physical site `o+t+j`. Choose any `w ≥ l`.
With `K = 2^66`, the origin is `o = 202(Kw+1)`. The left clear is at
`200+202Kl` and the right clear at `o+202+1818Kn`. Only the endpoints
encode the magnitudes. The fixed program occupies 106 cells below
the trigger. `Tape.leftWrite` and `Tape.rightWrite` show that a single
external clear can shorten either magnitude at any restored checkpoint.

## Tests of actual carry propagation

For each arrow in the chain

```
180 → 168 → 148 → 128 → 116 → 94
```

there is a one-cell intervention theorem. For carry, set the opening
bits through the source to ones and select increment. For borrow, set
them to zeros and select decrement. The higher data bits are arbitrary.
Force the source at its closing time to either value r while leaving
the rest of that physical row intact. At its own closing time the next
bit is its opening value XOR (r XOR direction), where increment is 1.
Thus an intervention can cancel an active carry or create a missing one.

The first three links are `Ready.link34`, `link45` and `link56` in
[the six-bit proof](../../../Rule30/DoubleTapeRipple.lean). The last two are
`Ready.link67` and `link78` in [the byte proof](../../../Rule30/DoubleTapeByte.lean).
[Band.Has.run](../../../Rule30/DoubleTapeBand.lean) tracks the known prefix
under every possible higher continuation. A final known one forces
the neighboring OR and loses only one cell of certainty in that tick.
All local tables use kernel reduction.

## Repeat interval and limits

Every positive transfer restores all 106 program cells. The certified
period is `2020·2^66 = 149049692115573177057280` ticks. This is a
sufficient period, potentially much longer than necessary. The
[clock proof](../../../Rule30/DoubleTapeByteClock.lean) starts from the verified
129,280-tick return down to ray 184. Thirty applications of the
three-cell extension give a return down to ray 94. The geometric
endpoint remains outside this region until its zero checkpoint.

The closing observations need only 62 ticks. The byte has no proved
common closing time or autonomous reuse after the zero write. The
unbounded movements still transfer in a fixed direction. This leaves
the problem of choosing the next instruction and reusing both counters.

## Replay

```sh
lake build Rule30.DoubleTapeBytePair
python3 -B -m unittest discover -s tests -p 'test_double_tape_byte.py'
python3 -m research double_tape_byte 0 0 255 --up
python3 -m research double_tape_byte 0 1 255 --up --force 180 0
```

The Python script addresses the sparse initial row exactly and evolves
the 125-cell light cone of the first opening. The first example wraps
255 to 0. The second has a positive right input. Its first three closing
bits are observed as ones before the edit and its five later outputs as
zeros, giving 7. Tests cover all 1,024 opening cases and replay the
individual carry interventions. The astronomical checkpoint intervals
are handled symbolically in Lean.
