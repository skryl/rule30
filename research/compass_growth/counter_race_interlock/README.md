# Eleven initial sites choose a late counter branch

The [quotient receiver](../counter_race_store/README.md) can use the
earlier INC X writes to decide DEC X. Here the ordinary two-counter
program runs on a new encoding of **all** nonnegative X and Y. Adjacent
inputs Y = 13q + 12 and Y + 1 share the same initial exterior and differ
only inside a width-eleven interval. On equality X = P, this bounded
change jointly controls an arbitrarily late DEC Y, the following carry
write and the first stationary alarm. Both rows are legitimate machine
inputs and evolve without intervention.

## The two runs

Set T = 286(P + 1) + 138 + 11(2 + Y), with Y = 13q + 12. The difference
is confined to sites −5 − T through 5 − T. Its rightmost site is
exactly 5 − T. At every tick through T − 2 the rows agree at **all**
sites from 4 onward. Their raw instruction choices before the disputed
visit agree.

| At X = P | Short input Y | Long input Y + 1 |
| --- | --- | --- |
| Machine state at T | DEC Y, X = q, Y = 0 | DEC Y, X = q, Y = 1 |
| Sites 4 through 7 at T | `1101` | `0001` |
| Branch | halt | decrement and go to INC X |
| Site 6 at T + 1 | 0 | 1 |
| First `0011` at sites −2 through 1 | T + 3 | follows the later digit tests |

On the long input the machine reaches X = q + 1 and transfers it to
Y by ordinary DEC X and INC Y steps. The first positive refill reads
the changed credit at age 296. At the ith positive refill, counting from
zero, the propagated discrepancy is at **site 302 + 143i**. Undoing the
current suffix at that age recovers the actual earlier write. At all
q + 1 positive refills the continuing receiver accepts and the same
receiver on the halted orbit rejects. Those latter reads are diagnostics
after the short machine stopped.

Take Y + 1 = 13^(k + 1) for k + 1 further digit reductions before
the long alarm, or Y + 1 = 2 × 13^(k + 1) for permanent silence. Lean
checks all intermediate detector ticks. The result holds independently
of k. A mismatch X ≠ P still reports at the original comparison.

## How the initial interval works

At an ordinary positive Y visit, flipping site −9 fourteen ticks earlier
produces the short visit and the first report three ticks after that
visit. The proof needs only a strip of the periodic background. Even
a scheduled terminal contact just one visit later lies beyond its
causal boundary.

The encoder pulls this change back once, before launch. At T − 14 the
needed sites are −19 through −9. The Rule 30 inverse keeps all larger
sites unchanged. Cropping that inverse to the corresponding eleven
initial cells preserves the required strip. The right edge of the
discrepancy moves one site per tick and so reaches site 5 at T.

For a Y immediately preceding a multiple of 13, build the ordinary
layout for Y + 1 and apply that finite replacement. Every other Y uses
the ordinary layout. The equality reference used for the inverse has
X fixed to P, so the negative half of the final input depends only on
P and Y. The nonnegative half depends only on X. The words inside the
eleven positions depend on P and Y and may differ at several sites.
The width bound concerns the changed initial region. It places no
constant bound on the work required to compute the inverse.

The reader uses site 3 to distinguish the short report from ordinary
hot contacts. The short report reaches the stop label after one tick
and the stationary detector two ticks later. The ordinary hot report
reaches the stop label after twelve ticks and the detector eight ticks
later. The receiver for X still reads an unbounded finite suffix.
The two-register table is fixed and the Y numeral layout is still
prepared at launch.

## Checks

```sh
lake build Rule30.CompassGrowthCounterRaceInterlockEcho
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_interlock.py'
python3 -m research compass_growth_counter_race_interlock 0 1
python3 -m research compass_growth_counter_race_interlock 1 12
```

At P = X = 0 the inputs 25 and 26 differ only at −724, −717 and
−716. Their opposed branch occurs at 721. The first input reports at
724. The second remains silent. At P = X = 1 the inputs 168 and 169
separate at 2580 and report at 2583 and 5625. The replay checks every
emitted label against the machine table, with no visit schedule passed
to the decoder.

The Lean namespace ends in
`Race.Cancel.Feedback.Cascade.Division.Store.Interlock`. The main
results are `split`, `simulation`, `launched`, `correct`, `paired`,
`unbounded`, `history` and `echo`. The more general `alarm`, `branch`
and `reject` lemmas describe diagnostics at a selected positive visit
on any pass. The paired encoding uses this construction at the first
pass carry boundary.
