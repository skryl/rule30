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
absolute time. This first program uses decrements only.

## Complete state recovery

`Drain.unique` proves that a row at an instruction boundary determines
exactly one configuration. `Drain.decode` reads the PC and both counters
from packed finite cones. A known start of the alternating western tail
gives the search bound. In particular, if the tail starts at −2u with a
high cell, it forces site 0 high permanently after at most 9u ticks.
The decoder needs no initial configuration or elapsed time.

## Repeated increments

`Rule30.Two.Bounce` adds a seventh instruction. The zero exit of
`test` now increments X before returning to `loop`. Site 2 distinguishes
that increment from a halt. Physical control and every operand are
still read directly from the row.

The X lane appends y+1 fixed copies of `010` after the x copies of
`10`, inserting a leading blank before each bit to put the X pulse
in the second slot. The Y lane stays unchanged. At X=0 the first
`010` spends a single frame and leaves `10`, exactly a new X unit.
The next positive X test consumes that unit in two frames.
`Bounce.credit`, `Bounce.debit` and `Bounce.cycles` prove that from
(0,j+3k) the program returns to (0,j) on the same layout after 384k
ticks, executing k increments and k positive X decrements.

The stationary alarm still has just one candidate tick, 128y+123.
Below 2x it fires for even y. From 2x onward it fires exactly when
(y−2x) mod 3 is one. The recharging program uses a finite supply of
blocks and has a decidable halting set. The single-site reprogramming
result above pertains to the original drain layout.

## Verification

```sh
lake build Rule30.DoubleLiveRouteDrainRead Rule30.DoubleLiveRouteBounce
python3 -m unittest discover -s tests -p test_double_live_drain.py
python3 -m unittest discover -s tests -p test_double_live_bounce.py
```

`double_live_drain.py` reads the instruction and its operand directly
from each checkpoint. Tests compare the readout with an independent
counter machine, check every intervening detector word and compare the
whole possible difference support after a one-site intervention.
