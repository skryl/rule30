# Literal controlled writes and a stationary two-operand loop

Import `Rule30.TwoFiveToffoliArithmetic` for the full construction.
The names below are relative to `Rule30.Two.Feedback.Five.Toffoli`.
Ray j at tick t is physical site j+t. In packed words bit zero is
the leftmost site.

## Three guarded outputs at a common tick

Take any w-bit tape at rays −w through −1. Choose T to be any
positive multiple of 1024 S(w), with S(w) = 4^floor(w/3) 2^(w mod 3).
Initially put the following material in the next 2T+1 cells.

| Ray | Contents |
|---|---|
| 0 through 20 | 1256018 + a + 8c |
| 21 through 2T−1 | zeros |
| 2T | q |

The three bits a, c and q are individual editable cells at 0, 3 and
2T. Both exterior regions are free. At T the original w-bit strip
has returned. The next ten cells are

```
a XOR (q AND NOT c),  1,  q,  c,  1,  0,  NOT q,  0,  q,  1.
```

Each of the three results has a true right guard. The extra q at
offset 2 places all three bits in the first five cells.
[`Ready.send`](../../../Rule30/TwoFiveToffoli.lean) proves the three guarded
results and the extra copy. The proof uses the full ten-cell packed
word. It works at a common fixed time for every input. In particular
an isolated edit of q affects the write at its earliest possible tick.

The register without q returns after 1024 ticks. The three-ray
recurrence bound extends this return through the lower strip.
The incoming q advances two rays per tick along the zero interval.
Twelve ticks before the end the two parts meet. A finite certificate
checks the collision for all nine unknown cells above the leading q.
[`card`](../../../Rule30/TwoFiveToffoliCard.lean) puts this on the
[adaptive instruction tape](../five_resume/README.md).

## A second operation uses the three results

Take nine more rays below the write, occupied by 419 or 86.
[`reuse`](../../../Rule30/TwoFiveToffoliReuse.lean) gives the next guarded
output six ticks after the write. Let z be the actual written bit.

| Command | Value at physical site T−3 at tick T+6 |
|---|---|
| 419 | z AND (q OR c) |
| 86 | z AND NOT (q OR c) |

The same trajectory supplies z, q and c directly from the first
five cells. The receiver needs no external read or re-encoding.
With just those nine lower rays the pair takes 65,542 ticks.
For w additional continuation cells use a multiple of 1024 S(9+w)
for T. Only the inverse through the six-tick receiver is needed for
those w cells. Its command word shields the entire continuation from
the three inputs. `dual` packages the pair as one adaptive instruction.

## A 14-tick switch for long arithmetic tapes

[`Switch`](../../../Rule30/TwoFiveToffoliSwitch.lean) gives a separate
short instruction whose result is a single guarded bit. Put the
following 28-bit word immediately to the left of the incoming q
at the origin.

```
6605673 + 2^16 a + 2^25 b + 2^26 c + 2^27 d
```

The five variable sites are −12, −3, −2, −1 and 0. At tick 14,
physical site −14 contains

```
a XOR ((q OR d) AND NOT (b OR c)).
```

Site −13 is true. Thus b and c can be a two-bit register whose
zero condition gates a write. No right context is required for
this operation. At ticks 0 through 13 the left boundary pair of
the word has the following packed values for all sixteen commands.

```
1 3 0 2 1 2 1 2 3 0 3 0 3 0
```

As a result the inverse for the entire following tape is common
to every command. `Switch.edit` identifies exactly the sites that
change. The edit claim applies to the actual entry row of the
switch. For a later instruction this can be a row reached after
earlier operations.

## Two arithmetic operations on every stationary return

[`Switch.Loop.all`](../../../Rule30/TwoFiveToffoliArithmetic.lean) gives
one ultimately periodic input for an unbounded number of cycles.
Each cycle consists of the first switch, a
[guarded subtraction](../five_rearm/README.md) of width k+1 base-four
digits, the second switch and another subtraction of width l+1.
A final sequence of westward steps returns the bit to the origin.
Using the switch functions F and G and the initial bit q at that
return, the written operands and live borrows h and r satisfy

```
A' + (1−F(q)) = A + 4^(k+1) h
B' + (1−G(h)) = B + 4^(l+1) r
next q = r
```

For countdown lengths u and v the westward step count is
1078+12928(u+v)−8(k+l). Extend v to keep this nonnegative as
in `Switch.tuned`. The whole period is 13052+142208(u+v).
`Loop.Trace.write` proves both equations from raw arithmetic
observations. `Loop.Ready.changed` and `edited` allow a one-cycle
edit of any subset of the first four command cells. Later cycles
use the original commands and the newly computed state.

For example choose A=B=0, F the identity and G negation.
`Switch.reversed` proves that a single edit at site −12 on any
return reverses every future returning bit. All later instructions
stay intact. This construction still refreshes both operands and
both commands from the tape on each cycle. Only the guarded bit
persists between cycles. It leaves open how to retain two evolving
unbounded operands.

## Reproduce

```sh
lake build Rule30.TwoFiveToffoliArithmetic
python3 -m unittest discover -s tests -p test_two_five_toffoli.py -v
```

Build `orbit_fast` and `preload_fast` to include every test.
[The replay](two_five_toffoli.py) uses one raw cone for each run,
including any requested one-cell intervention.

```python
from research.two.five_toffoli.two_five_toffoli import Loop, Switch, replay, reuse

assert reuse(0, 0, 1) == ("1110100011", 1)
loop = Loop.tuned(Switch(), 0, Switch(1), 0)
assert [r.outgoing for r in replay(loop, 0, 3)] == [1, 0, 1]
assert [r.outgoing for r in replay(loop, 0, 3, flip=(1, -12))] == [1, 1, 0]
```
