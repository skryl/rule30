# Same-phase feedback for two counters

`Rule30.Two.Feedback` implements a particular ordinary two-counter loop
for every pair of natural inputs. Its instructions are

```
testX    DECJZ X testY stop
testY    DECJZ Y testX refill
refill   INC Y testX
stop     HALT
```

The nonzero exit decrements. `X` counts remaining passes. Each pass
reduces a positive `Y` or increments a zero `Y`. In particular a single
trajectory can take both exits of `testY` arbitrarily many times.

The input zips two unary words `X` and `h` on the left, with a live
102-site packet on the right holding `b`. The second register is
`Y = h+b`. Canonical inputs take `h=Y`, `b=0`. The left word depends
only on `X,h` and is identical for the two possible live inputs. The
fixed tail periods are 12238 and 1. `TwoFeedbackInput.lean` constructs
an `Encoding` and proves initialization. `TwoFeedbackTape.lean` reads
the two unary tracks to exhaustion.

Relative to each launch the wires are

| Tick | Site | Value |
| ---: | ---: | --- |
| 0 | −1 | X positive |
| 0 | −13 | h zero |
| 0 | 82 | b |
| 1 | 0 | X zero |
| 98 | 25 | Y zero |
| 98 | 33 | low bit after decrement |
| 520 | −240+82 | XOR of sites 25 and 33 at tick 98 |

The last three rows apply on a positive X. At tick 520 the entire
packet and the remaining left tape are in launch format again with
origin shifted 240 sites left. `View.step` assigns a
positive duration to each source instruction. `Ready.decision` and
`Ready.persistent` prove that complementing only the physical Y-zero
output, with no other changes, reverses the next stored bit and every
later stored bit through X exhaustion. These statements include all
four combinations of `h=0` and `b`. `TwoFeedbackGate.lean` certifies
the propagation using packed Rule 30 steps and a finite continuation
bound. The ordinary orbit runs without edits.

```
python -m research two_feedback 5 1
python -m research two_feedback 5 1 --edit 1
python -m unittest discover -s tests -p test_two_feedback.py
```

The replay evolves one cone from the encoded row, checks every full
packet and samples raw wires. The optional edit uses zero-based pass
numbers. This loop has fixed control, consuming unary tracks and one
rewritable bit. It gives no general branch to arbitrary instructions or
unbounded independent increments. Its stop is tracked in a moving
frame, with no fixed detector claimed for this general loop.
