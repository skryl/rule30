# A single-valued Queue simulation on the Duel family

Import `Rule30.ForwardLoomHistoryStrip`. In `Rule30.SparseTag.History`, suppose two complete physical rows
are equal. They can come from different candidate inputs, and each
can be observed at an arbitrary ordinary Rule 30 tick. Then the
inputs and observation times must agree.

```
snapshot m n b t = snapshot i j c u
    implies m = i, n = j, b = c and t = u.
```

This is `unique`. It holds even off strobe and after any first
alarm. In particular `single` proves that the simulation relation
never assigns two different source states to one physical row.
The growing time coordinate is essential. Even after the source
enters a cycle, the corresponding Rule 30 rows remain distinct.

## The mark and the two distances

Use the same literal frames as [Duel](FORWARD_LOOM_DUEL.md).
The 14-slot input spells `(E if b else D) U^(m+1) D U^n E`,
with N = 14(m+n+4) bits. Its source mark is a one at phase 3.
The detector always tests `0011` on sites −2 through 1.
It rings exactly for unequal counts or a leading E. A tie with
leading D stays silent forever, and `perpetual` proves that its
original cyclic tag queue remains nonempty forever. There is no
empty-state fallback in the simulation.

Only the spacing changes from [Stride](FORWARD_LOOM_STRIDE.md).
Replace each operand r independently by

```
padding(N) + 2^(N+1) r.
```

These values are used for the two physical distances. The same
padding on both preserves equality. Its choice also preserves
the tap polarity. At the length-only contact tick T the sampled
cell is again the fourth bit of the first generated token, with
the known polarity correction. `endpoint` proves this for the
actual raw clock on the reporting orbit. `exchange` proves that
the b branches differ at just one site then.

The first positive time is T + 15 + 286 min(east,west), plus
53 for equality or 42 otherwise. `early` places any first mark
before this report. `exact`, `nonregular` and `initialized`
give the language and positive-duration simulation guarantees.

## Recovering a history

The calibrated Queue has a last one followed by the blank right
exterior. It moves right exactly one site per tick. The endpoint
aligns the moving upper bands in any two equal snapshots.
`Clock.sameResidue` turns agreement of such bands into a congruence
of observation phases. To include ordinary ticks, first repeat the
two equal updates by the number of ticks in a strobe. Rightward
rays depend only on themselves and higher rays. This gives the
same band equality at actual strobes, where the dyadic Queue
period test applies.

Let a = 3(N+3), and let z be the sum of the contact site for
operand zero before the new padding and the distance of Queue
tap a+1 below its header. Both are length-only quantities.
`Layout.tags` recovers the following label modulo any power of
two supported by both candidates, up to exponent a.

```
label = z + 286 (padding(N) + 2^(N+1) m).
```

Choose padding so that floor(label/2) is divisible by 2^N and
not by 2^(N+1). The construction sets one bit at a time. Adding
2^k to the padding changes the quotient by 143 × 2^k and
therefore toggles bit k without changing any lower bit. For
different lengths, the smaller precision already separates the
labels. At the same length the remaining digits distinguish m.
The length then fixes n. With these distances known, the right
edge determines the tick. Rule 30 is injective on rows that agree
far enough to the right, so b is also fixed by its distinct value
at contact.

There is a finite version too. Given the position r of the last
one, the cells from zero through r determine the complete history
by `Strip.unique`. The tap ray always lies on this side of the
origin. A discrepancy there would reach the sampled bit or survive
from it. The last-one position is an assumption of this passive
test, and the window has no uniform size. The raw Queue clock
still uses an input-specific strobe multiplier, and the physical
installation uses the common schedule and length-dependent
padding. No decoder operates the detector. Universal cyclic tag
simulation remains open.

## Checks

```sh
python -m unittest discover -s tests -p 'test_forward_loom_history.py'
```

The tests check binary lifting and recovery using representative
biases, including values much larger than the available modulus.
They also check ordinary-time phase separation on small actual
moving bands. The family-wide claims use Lean.
