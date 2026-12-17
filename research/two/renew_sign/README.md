# A comparator selects signed arithmetic and a later zero test

Import `Rule30.TwoRenewSign`. The namespace is
`Rule30.Two.Renewal.Sign`.

The [compressed renewal comparator](../renew_compare/README.md) starts at
two arbitrary phases. Its live packet chooses INC Y on acceptance or
saturating DEC Y on rejection. The next instruction is DECJZ Y.
Its branch bit is **the zero of the new Y value**. One or both of the
starting phases may be used as the operand, or an independent operand
may be supplied. No predicted comparison goes into its encoding.

`Query.signed` proves the choice for every natural Y. The same raw
operand serves both signs. `Query.opposed` gives both arithmetic
outcomes after a one-site intervention on the command. `Query.finite_alarm`
proves a single stationary detector hit iff the new value is zero,
and excludes all other ticks. `Query.case_split` gives the schedule on the
same receiver after reversing the command.

## Using a fresh data bit again

Write Y as `2*A+r`, where `r<2`. Take any k with `A<4^k`.
The sign bit c is one for debit. A header emits the complemented
parity and sends c to the high bank. For every base-four place of
A, low to high, use two raw signed digits.

1. Digit d receives c and writes `e=(d-c) mod 4`.
2. The actual high bit of e becomes the command for a second digit
   whose input is `floor(d/2)`. Its high output becomes the borrow
   for the next place.

The resulting borrow is `[e≥2] AND [d<2]`. The high bit in the first
digit carries place value in the new number as well as influencing
the rest of the calculation. Only the old operand supplies the second
digit. `pair`, `arithmetic` and `Ready.read` prove these claims.

At the end, a borrow occurs exactly for a debit with `A=0`, equivalently
when signed Y is zero. For a positive result, the new high digits
together with r represent the result minus one. This representation
implements the immediately following DECJZ. The zero flag disambiguates
wrapped digits and leaves a guarded command for more operations.

## Physical locations and causality

Let D be the number of comparator turns plus two turns of packet recoding.
The sign reaches its live cell at tick `13*D+2`. Place i (zero based)
writes at tick `13*D+21+26*i`. Its high cell lies 15+18i sites west of
the sign cell. `Query.recaptured` shows this bit enters the next physical
command two ticks later and two sites farther west.

`Query.reverses` covers a single edit of that new high place bit on the
running row, with the same stationary receiver. The presence or absence
of a hit reverses exactly when

```
floor(A / 4^i) < 2.
```

This condition means the original high bit of that place and all
higher places are zero. There are examples at every index i with an
arbitrarily long remaining chain. The edited branch intentionally
corrupts one written place, so it need not represent a legal execution
of the source arithmetic.

The final zero reaches the receiver at `13*D+10+26*k`. The Lean
installation uses 2049 times `D+2*k+114` turns including padding, then
four more ticks for the stationary hit. It has a length-only finite
bound, a period-two left exterior and a blank right exterior.
Python checks a shorter sufficient guard and reports its own date.

## Continuing into the other register

`Ready.four` and `Query.four` cover four ordinary instructions with
a fresh X bank following Y. A nonzero signed Y selects INC X while
zero selects DEC X. A final DECJZ X uses the resulting X. The labels
and both final destinations are arbitrary subject to those four
instruction shapes. Every register value and branch is decoded from
the uninterrupted orbit. The arithmetic represents a signed update
and an immediate debit as one pass. The two banks are provided
in advance, and the proof does not recycle either bank for an
unbounded loop.

## Replay

```sh
lake build Rule30.TwoRenewSign
python3 -m research two_renew_sign 1 1 1 0 1 --width 3
python3 -m research two_renew_sign 1 1 1 0 1 --width 3 --flip sign
python3 -m research two_renew_sign 1 1 1 0 9 --width 3 --flip 1
python3 -m unittest discover -s tests -p test_two_renew_sign.py
```

With the first four parameters fixed as above, the query rejects.
For Y=1 the command at tick 340 selects debit, producing zero and
a stationary hit at 4190. Reversing the sign yields 2 and no hit.
For Y=9 the ordinary result is 8. Changing the just-written high
bit of digit 1 sends a borrow through the last place and creates
the hit at 4190. The tests use `preload_fast` and observe every
tick through the stationary guard. They also check the physical
high-bit rereads and all selected outputs.
