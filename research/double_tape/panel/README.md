# A geometric marker drives an infinite borrow chain

[The Lean construction](../../../Rule30/DoubleTapeCascadePanel.lean) joins the
traveling endpoint and the [infinite digit stream](../infinite/README.md).
The inputs are a natural operand b, a sampling index n and an endpoint
distance m with `n ≤ m`. The command is computed from the arrival of
the marker. The finite input patch sits between two fixed periodic
backgrounds. It has no observation-depth parameter.

Put `t = 4040n+1`. The physical cell at tick t and site 202−t is one
exactly when `m=n`. The later terminal cells all use the same absolute
ray. For **every** k at least the base-four width of b, the cell at
tick `t+8k` and site `202−t−8k` is one exactly when both `m=n` and
`b=0`. The k staggered opening digits give b. The closings have the
following arithmetic.

| Geometric state | Operand | Closing value |
| --- | --- | --- |
| `m>n` | any b | b |
| `m=n` | positive b | b−1 |
| `m=n` | zero | `4^k−1`, with terminal borrow |

For fixed b and n the lower input is independent of m. A single clear
at site `202+3636n−8080n` can advance any later endpoint to this
sample. `panel.compare` proves that every lower cell in the moving
frame agrees through tick 4040n. This intervention switches the
physical command and the resulting arithmetic at every sufficient
observation depth. The original farther marker remains on the row.

## Construction

[The inverse](../../../Rule30/DoubleTapeCascadePull.lean) prepares a given
infinite operand below a specified upper row. Each block of eight
ticks uses a finite triangular inverse and the same synchronization
window as the infinite zero extension. The upper marker-free input
returns after 202 ticks. An initial seven-tick phase shift lets
505n+1 inverse blocks place the first digit exactly at the sample.

[The arrival proof](../../../Rule30/DoubleTapeCascadeArrival.lean) shows that
the timed operand is unchanged by a marker at or beyond the sample
distance. The marker supplies the independent command. A spatial
translation of 8080n places the same phases of the period-4064 left
background and period-101 right background on all inputs.

This handles one scheduled operation. The position of the marker
determines its outcome. The construction does not yet choose a
subsequent operation, recycle the resulting digits or supply a
stationary alarm.

## Replay

```sh
lake build Rule30.DoubleTapeCascadePanel
python3 -B -m unittest discover -s tests -p 'test_double_tape_panel.py'
python3 -m research double_tape_panel 256 1 2 --digits 8
python3 -m research double_tape_panel 256 1 2 --digits 8 --shorten
```

The two commands read 256 and 255 respectively at closing. The
checker computes only the exact light cone being observed. The
triangular inverse works downward, so every wider crop gives the
same bits on the overlap. The tests compare nested crops and replay
a single endpoint flip with a separate orbit sampler.
