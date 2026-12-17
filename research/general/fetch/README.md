# A copied operand controls a temporary write

One ordinary Rule 30 orbit runs a selector on any sequence of pairs
`(a,b)`. The selector's state is a single bit `s`. Each pair has two
original addresses `A,B` and a third address `R`. The state transition
is `s ? a : !b`.

* The upper address `B` receives `b XOR s`, then its complement.
* Address `R` is zero for one tick before receiving the old `b`.
* With state zero, the lower address `A` receives `a XOR b` and
  then recovers `a`. While this temporary value is present, changing
  just that one cell can change the next selector and arbitrarily
  many later commands.
* The next pair has the very same interface. Its input cells are
  independent of the two current inputs and the initial selector.

The unedited orbit and the effects of changes to copies of that orbit
are separate theorems. The proof identifies the old value by changing
its original cell and tracing both its later copy and its effect on
the lower address.

## Addresses and ticks

Use the right-moving coordinate `r(t,j)` for the physical cell at
`j+t` at tick `t`. One step has the form

    r(t+1,j) = r(t,j) XOR (r(t,j+1) OR r(t,j+2)).

For pair number `k` starting at zero, put `j = −458k` and
`t = 15 + 312k`. Its three addresses are
`A = j−267`, `B = j−199`, `R = j−234`.
In an ordinary run the following exact values hold.

| Tick | Address | Value |
|---|---|---|
| 0 | A, B | a, b |
| t | j+4 | s |
| t+128 | A, B | !a, !b |
| t+129 | A, B | a, b |
| t+137 | B, B+1, B+2 | b, s, 0 |
| t+138 | B | q = b XOR s |
| t+139 | B | !q |
| t+163 | j−238 | s |
| t+164 | A, R | !a, 0 |
| t+165 | A, R | a, b |
| t+186 | A | z = a XOR (!s AND b) |
| t+191 | A | a XOR s |
| t+312 | j−454 | the new selector u, equal to a if s, else !b |
| t+449 | B of the next pair, plus one | u |
| t+450 | B of the next pair | next b XOR u |

At state zero the upper operand is complemented at offset 139,
copied into the zeroed cell at offset 165, and selected through
that copy. The copy can still be made at state one, in which case
the lower operand is selected.

To repeat the state-zero computation on completely unrestricted pairs,
follow each pair by the fixed pair `01`. Start with state zero. Each
inserted pair puts the previous `b` into **both** its own original
addresses, first the upper address at offset 138, then the lower
address at offset 186. Its lower address changes to `!b` at offset
191. The next independent pair starts with selector zero again.

All inputs are literal single-site choices at tick zero. The initial
selector is at address 25. With a finite input followed by zero pairs
the common left tail has period 458, or period 916 with the intervening
`01` pairs. All positions at or beyond 38 start blank. These results
use a different pair of original addresses at each stage. They do not
give a way to return to an arbitrarily earlier pair.

## What changes to the orbit test

At offset 129 change the two stored cells. The entire resulting row,
including all cells outside the read region, is exactly the row from
changing those two literal input sites in the seed.

On another copy, keep the command and selector intact. Set the two
writes at offset 165 to arbitrary `x,y`. The next selector will
be `x` for state one and `!y` for state zero. The literal three-cell
neighborhoods before and after the intermediate write satisfy

    t+185     A, A+1, A+2 = (x XOR s, s OR y, 0)
    t+186     A = x XOR (!s AND y)

Now let `z` be the value on `A` at offset 186, with or without
one more replacement at this instant.

    t+190     A, A+1, A+2 = (!(z XOR s), !(s OR (b AND y)), s)
    t+191     A = z XOR (s OR (b AND y))

For state zero the last operation is an in-place Toffoli controlled
by the *old* stored operand `b` and the *new* copy `y`. All eight
combinations of `b,y,z` are allowed. For `y=b` and the original
intermediate value, the two toggles cancel. Changing just `z`
can also affect the next command. Its controlling state is

| Condition | Next selector |
|---|---|
| s = 1 | x |
| s = 0, x = 0 | !z |
| s = 0, x = 1 | !y AND z |

In particular, with `s=x=0` either choice of `z` is transmitted.
The two commands at later stages differ exactly while all intervening
pairs have equal components. The first unequal pair still gets different
commands and then merges the selectors. Later upper inputs and copies
are the same in both experiments. This holds for every length.

A separate check permits setting the command `q` at offset 138 and
the later selector `e` at offset 163. Before replacing `e` its value
is `s` if `b` is one and `q` otherwise. Before replacing `x,y` at
165 they are `a` and `b AND !(s AND q)`. Without a further change at
186, the exact next selector for these arbitrary assignments is

    e = 1     x AND (s OR !b OR (q AND y))
    e = 0     !y OR (!s AND b AND !q)

With `b=0`, setting just the command selects either new operand,
with the usual complement on the copy. With `s=0,b=1`, changing
only the selector to one instead exposes the AND of the new operands.
Every case restores the unprocessed tape.

## Replay

Run these commands from the repository root with Python 3.

    python -m research fetch 10 01 11 01 00 01 01 01
    python -m research fetch 01 11 00 00 10 00
    python -m research fetch 01 11 00 00 10 00 --temporary 0 0
    python -m research fetch 01 00 --written 0 0 1 --selector 0 1
    python -m unittest discover -s tests -p 'test_fetch.py' -v

The first command inserts the reset pair after each data pair.
In the next two runs the temporary cell in pair zero changes from
one to zero at absolute tick 201. Pair four (`10`) is the last
pair with a changed command. The last replay exercises the AND case.
The simulator uses integers with the low bit at the left and advances
the actual row one tick at a time.

## Formal entry points

Import `Rule30.FetchReuse`. All declarations below are in
`Rule30.Fetch`.

* `load`, `source`, `original`, `fixed`, `train_fixed` and
  `train_period` specify the two input encodings.
* `reuse`, `next_selection` and `stream` give the unedited scans.
* `restored` and `late_copy` identify a change to the stored data.
* `first_gate`, `second_gate`, `relay`, `deliver` and `propagate`
  certify the two later gates, substitutions and all later commands.
* `controls`, `written`, `resume`, `switched`, `archived`,
  `command_lifetime` and `unbounded` cover the alternate changes.

The finite checks bound the exterior by the one- and three-tick
prefix lemmas in `Stride`. Each substitution returns a complete
packet and a four-cell input state. The light cone protects the
remaining infinite suffix of unprocessed pairs.
