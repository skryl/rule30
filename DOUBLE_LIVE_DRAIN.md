# A conditional second decrement with physical control

The six-instruction program in `Rule30.Two.Drain` repeatedly consumes
one or two Y units depending on whether X is zero. Both paths return to
the same representation. Every instruction has a fixed local readout
on the current Rule 30 row. The program runs without external edits.

| Instruction | Counter | Positive exit | Zero exit |
|---|---|---|---|
| loop | Y | test | gate |
| test | X | extra | loop |
| gate | X | stop | sink |
| extra | Y | loop | sink |
| sink | X | sink | sink |
| stop | — | halt | halt |

Positive exits decrement the tested counter. Zero exits preserve it.
The two input streams are independent. X consists of x copies of
`0100`. Y consists of y+1 copies of `11`. Both end in zeros. The Live
encoder places these raw beads in a finite patch between fixed tails,
and the initial instruction requires site 1 high. Higher positive
sites are arbitrary.

## Returning after the branch

At loop entry `Ready x y z` relates the two registers to the entire
western side of row z and the PC bit at site 1. The first Y test reads
the complement of site −187. The X test reads site 1 after 122 ticks.

* If X is zero and Y is positive, the next loop starts after 128 ticks
  with registers (0, y−1).
* If X is positive and Y is at least two, the next loop starts after
  256 ticks with registers (x−1, y−2). At tick 128 the extra instruction
  reads the second Y test.

`single`, `double`, `repeated` and `pairs` prove these returns for
arbitrary register sizes. At every instruction boundary, `label` reads
the full PC from sites 0, 1, −1, −59 and −65. `instruction` proves the
next label, its positive duration, the complete next configuration
and silence on the half-open interval before arrival.

The original Live literal detector on −64 through 2 fires at tick
128y+123 exactly when **y is even and y < 2x**. `Ready.fires` excludes
all other ticks and `classification` proves the corresponding halting
criterion for the ordinary register machine.

## What a one-cell edit changes

For X equal to zero or one, setting site 1 at tick 122 to v produces
exactly the row of the alternative input X=v, for a common right
exterior. The proof `change` is an equality on all integer sites.
`choose` proves a new valid configuration and a physically different
PC at the same tick 128. The bit at site 1 now distinguishes the extra
decrement from a return to the loop.

With initial Y=k+2, `steer` proves the edited orbit closes on the same
layout and can continue for another k loops. The next Y tests at those
loop entries are opposite by `changed_test`. The read times are
128+128k and 256+128k from launch. The two paths consume different
portions of a common Y stream. They do not rewrite that stream at equal
absolute time. The construction has no increment instruction and gives
a decidable program family.

## Verification

```sh
lake build Rule30.DoubleLiveRouteDrain
python3 -m unittest discover -s tests -p test_double_live_drain.py
```

`double_live_drain.py` reads the instruction and its operand directly
from each checkpoint. Tests compare the readout with an independent
counter machine, check every intervening detector word and compare the
whole possible difference support after a one-site intervention.
