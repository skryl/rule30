# Which repeated units can read two digits?

A unary stack represents a number by repeating the same word. Each
division by five removes a low digit. An interesting candidate has
to keep working on **at least two low digits of the same stack**.
Picking two individually successful phase histories can be misleading
because the first two inlet phases have to change together.

For the first test, allow an arbitrary header, program and starting
cursor. Each stays fixed while the number of copies changes. A program
can include passive stores of any width. Require each division to use
at most 24 sweeps, keep the mass of an intermediate row at most 49
and return to *some* shifted unit of mass five. The unit and all
controller words may change for the next division.

Among the 165 profiles that survive four divisions, 160 allow just
one low digit in any given program. The remaining five permit two,
and the two digits have to be adjacent modulo five. These five profiles
are all the cyclic cuts of the same family, used by the
[base-25 pop](Base25.md). The search allows arbitrary phases after
the first two, so passing this test alone does not build a program.

## A forced change of phase

The profile of a word is its output on the first sweep from cursor
zero. Write this as a shift q and a row of highs w. Its mass is the
length of w. Subtract its first digit i from every digit of w to
get the normalized row z. A shift q from one through four and
a normalized z of length five give 2,500 initial candidates.

For a number with low digit d, put d copies next to the header and
call this the front. The rest of the population consists of blocks
of five copies. Each block leaves the entering phase unchanged.
Let x be the cursor after the front plus i, and y the cursor after
its descendants on the next sweep. Increasing d by one gives

```text
x' = x + q
y' = y + q + number of threes in (x + z)
```

All phase arithmetic is modulo five. The extra copy shifts the
initial cursor of the next sweep by q and contributes its own highs
to the front. Each high visits 3 exactly once as d cycles through
five values. Together these five crossings leave y unchanged
modulo five.

[Pressure.inlet, extend, period and branch](../../../Rule30/BobbinLogicReturnPressure.lean)
prove these facts and the necessary two-marker test in Lean. The
finite graph counts below are native search results.

## Enumerating possible continuations

[pressure.cpp](pressure.cpp) starts with the five translated rows
z+x+jq for j from 0 through 4. After sweep two at y, it tries all
later cursors until the first nonzero shift. During these neutral
steps, two rows with profiles differing only by translation have
identical options. The search keeps the shortest visit to each
such state. A nonzero shift must have mass five to begin another
division in this model.

An edge records the starting profile, x, y and the next normalized
profile. Repeatedly discard edges whose endpoint has no continuation.
This is an optimistic test because the chosen continuation may need
a different program. A profile's reported capacity is the largest
number of surviving markers on one of the five-element cycles above.

| Divisions possible | Initial profiles | Edges |
| ---: | ---: | ---: |
| 1 | 295 | 42,842 |
| 2 | 185 | 6,021 |
| 3 | 165 | 3,636 |
| 4 and onward | 165 | 3,037 |

The profile of 313231323323 is q = 2, w = 33002. Moving a prefix
to the end adds q to the moved digits, because each new copy starts
q phases later. The five normalized rows are 00224, 02242, 00200,
02002 and 03300.

The limit matters. At 26 sweeps the same five profiles still stand
out among 220. At 27 sweeps another ten pass, including the family
with profile q = 1, z = 00011. The test also does not cover other
masses, several interacting populations with correlated initial
values, or encodings that skip the division boundary.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/pressure.cpp -o /tmp/pressure
/tmp/pressure 24 49
/tmp/pressure 26 49
/tmp/pressure 27 49
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_pressure
lake build Rule30.BobbinLogicReturnPressure
```
