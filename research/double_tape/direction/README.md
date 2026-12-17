# A selectable up/down counter with a persistent zero write

[Rule30/DoubleTapeDigits.lean](../../../Rule30/DoubleTapeDigits.lean) connects
a two-bit arithmetic unit to the unbounded carry register. In decrement
mode a raw zero flag controls a persistent third digit. The next digit
then updates conditionally from the value written on that third digit.

All site numbers below are **moving rays**. At physical tick u, ray j
is physical site `j + u`. Let one operation take 16,160 ticks.

## Physical layout

Use the period-101 Compass stock from site 201 upward. At sites
186 through 200 place the low-bit-first word

```
4 · (592 + 256P + 2Q + R) + 2T + S.
```

| Ray | Role |
|---|---|
| 196 | P, the direction |
| 189 | Q, the low value bit |
| 188 | R, the high value bit |
| 187 | T, the zero-test input |
| 186 | S, a persistent bit |

The lower continuation is unrestricted for the arithmetic. For the
unbounded extension use stock below 186 with one clearing at site −2.

## One operation

At tick 4,040 ray 188 writes `R XOR (P AND Q)`.
At tick 16,160 all ten fixed cells have returned. The new direction
and value bits are

```
P′ = P
Q′ = !Q
R′ = R XOR [P = Q]
T′ = T XOR P.
```

Consequently the literal integer `Q + 2R` increments modulo four for
P high and decrements modulo four for P low. Theorem `motion` proves
this for arbitrarily many operations. Theorem `Ready.select` shows
that toggling only ray 196 at any checkpoint reverses the direction
without changing either value bit. A mid-run direction change here
is an external intervention.

Two specializations give additional state.

* For `P = 0, T = 1`, ray 187 reports whether the current value is
  zero at +1 and whether the new value is zero at +3. At +16,160,
  `S′ = S XOR [new value = 0]`. Theorem `down` proves the tests
  and the write on every decrement. The output stays in memory
  between successive zero crossings.
* For `P = 1, T = Q`, the relation `T = Q` persists. Theorem `up`
  proves that the literal three-bit value `Q + 2R + 4S` increments
  modulo eight.

The kernel checks all 32 assignments to the input bits, using 101-tick
blocks with a stock continuation. [DoubleTapeDirection](../../../Rule30/DoubleTapeDirection.lean)
contains the computation, [DoubleTapeUpDown](../../../Rule30/DoubleTapeUpDown.lean)
proves it describes the physical orbit, and
[DoubleTapeStepper](../../../Rule30/DoubleTapeStepper.lean) proves the arithmetic.

## Into unbounded memory

The lower marker prevents the whole row from returning. Above Q
everything returns after one operation. The rightmost changes after
successive doubled delays therefore give an unbounded sequence of
[carry rays](../cycles/README.md). Theorem `digits` pins the first
three to 189, 188 and 186, exactly the physical Q, R and S cells.
At every width n the first n taps recover the operation number modulo
`2^n` through the carry-register decoder.

Theorem `spill` starts at value one and decrements. At operations
`4m + 1` the machine enters zero and complements S. At the next such
event the fourth tap has updated by XOR with that newly written S
and a fixed polarity. This repeats indefinitely. The first four rays
in the example below are 189, 188, 186 and 183. The replay observes
the following triples of S after zero, previous fourth digit, and
next fourth digit.

```
1 1 1
0 1 0
1 0 0
0 0 1
```

The four-bit pattern is one finite observation of a proof quantified
over arbitrary operation counts. Only the first two digits have a
proved reversible direction control. An unbounded arithmetic
representation that survives arbitrary direction changes, and
autonomous routing of a zero to select the next operation, remain open.

## Reproduce

```sh
lake build Rule30.DoubleTapeDigits
python3 -B -m unittest discover -s tests -p 'test_double_tape*.py' -v
python3 -m research double_tape_direction --steps 9
python3 -m research double_tape_direction --up --steps 9
python3 -m research double_tape_direction --spill --steps 4
```

The Python replay evolves a finite suffix with exact stock above it.
An independent cone test also checks the raw physical values and the
effect of the one-cell direction change.
