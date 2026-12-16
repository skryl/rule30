# A moving gate that ignores a variable upper field

A single pair of Rule 30 sites tests whether a designated **lower
field** of an age increment is zero. The upper field can vary
independently. Both fields can have arbitrarily many bits. One
clock, one station and one contact serve the entire interval.

This extends the [all-zero gate](COPPER_GUARD_BOBBIN.md), which
required the entire increment to vanish. It is an arithmetic gate
on the actual orbit. The application must still connect the lower
field to a meaningful source computation. The one scheduled
contact remains a limitation for general cyclic tag halting.

## Parameters

Pick a program, an upper bound M on the lower field and an allowed
minimum width. Supply a computable total bound A(r) on increments.
The compiler chooses a larger width r+1 and padding h. Choose the
command rank k as a function of r and h with `25h+r+2 ≤ k+1`.
The gate uses an input-independent prefix length a below h, odd
multiplier p congruent to 1 modulo 4, and phase t.

The loaded word w has initial binary age

```text
E + 2^(25a) i      with 0 ≤ i ≤ A(r),  i mod 2^(r+1) ≤ M.
```

Choose any reference tape beginning with 0 at command k. Its age
B must be at least E. The contact falls at clock count `B−E+t`.
On the actual initial row `(rail u E v).row w`, the stationary
01 occurs at some time iff `i mod 2^(r+1) = 0`. The tail v of
the reference tape determines B. The hardware does not run w to
calculate the settings.

## Why one multiplier suffices

The bare moving tap has half-period `2^(k+1)`, after which its
value inverts. Split its cycle into `2^(r+1)` equally spaced
samples at distance `V = 2^(k+1−r)`. Each resulting vector of
samples inverts after half of its entries.

1. Choose r large enough that every such vector admits an
   arithmetic progression with an initial one followed by M zeros.
   This uses the digit-restricted progression theorem and the
   first change of color before a monochromatic run.
2. Apply the progression theorem again, this time treating the
   entire vector as a color. This gives a start s and a step
   `2^(25a) p₀` preserving the **entire** vector through A(r)
   increments. The radix `2^25` ensures `p₀ ≡ 1 mod 4`.
3. Let the selected progression inside that vector start at j
   with step d. Replacing p₀ by `p₀ + d·2^(k+1−r−25a)` shifts
   the vector index by exactly d per increment. It stays legal
   and ignores every multiple of `2^(r+1)`. Odd multiplication
   is invertible modulo the full period, so t can place the start
   at `s + jV`.

The proof is constructive at the level of the settings. The
finite search inside each padding size enumerates offsets and
multipliers and checks a numeric interval of the bare clock.
Termination is proved in Lean. Its cost is enormous.

## Checks

```sh
lake build Rule30.CopperGuardScreenRail
```

In namespace `Rule30.Copper.GuardScreen`, use `prepare` for the
existence theorem, `chosen` for the terminating search, and
`gate` and `alarm` for the physical result.
