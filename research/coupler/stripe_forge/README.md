# Growing the addition register on the orbit

An isolated `1` or `111` in a gap of zeros can supply the
[arbitrary-precision addition](../stripe_abacus/README.md).
The moving register grows during the flight. After its sum has
selected two physical repairs, the distance between the end defects
continues to change at arbitrarily late times and arbitrarily far
behind the eastern light front.

The key result is about a **single orbit**. The generated register
supports an addition and an unbounded sequence of physical spacing
commands. A logical meaning for all the later commands, or a second
addition that uses the remaining register, is still open.

## Two ways to initialize

* **Start with the generated register.** Choose width w ≥ 3, phase
  operand A and distance B. Through the last register site the
  initial field is exactly the ordinary Abacus layout. A finite
  eastern continuation gives the recurrence guarantee. This
  continuation lies outside the cones used for the two repairs and
  the complete sum readout.
* **Start earlier with the pulse.** Let E be the counter epoch from
  Abacus. Write e = A mod 2. Choose T as the first multiple of
  six among E+A−e, E+A−e+2^w and E+A−e+2×2^w. These three even
  numbers have distinct residues modulo three. The flight lasts
  D = T+B ticks. Its initial length encodes the operand distances.
  The arithmetic claim can also be checked starting at tick T
  with the two operands separately visible.

Take site zero at the high end of an intact alternating western
stripe. Site one is B mod 2. The next sites are zero up to
P = 2D + 3 + (B mod 2), where the pulse starts. Use `1` for
e = 0 and `111` for e = 1. The finite eastern continuation is
specified below. At tick T, with the origin advanced T sites,
the entire moving register is in phase E+A and the remaining
distance is B. All taps are generated from the pulse by Rule 30.

A single raw site t + 4 first goes high at t = D. The corresponding
collision origin is D + (D mod 2). The first two repairs take
4 or 8 and then 5 or 9 ticks. At the first simultaneous restoration
of eight pairs, three sites and the higher taps in that row give
(A+B) mod 2^w. The detector need not identify T or time out at a
prescribed deadline.

## Why the later changes are guaranteed

The proof builds a finite predecessor between the same alternating
exteriors. Its western header is one of the
[two inverse gates](../stripe/README.md). A six-periodic carrier
extends to a twelve-cell connector, followed by a finite length of
a second periodic word and an end defect. There are six alignments
for B modulo six and two possible pulse ages. Four ordinary ticks
give exactly the required pulse and its eastern continuation.

The inverse gate guarantees the growing gap and the
[recurring interior command](../stripe_halo/README.md).
A fixed translation and a finite advance preserve this guarantee
both at the pulse and at the loaded register. For every k there is
a later tick t ≥ k and an index i ≥ k with 2i+k < t. The field
matches the western stripe through 2i and then reads `0010`.
Two ticks later the four cells read `0000`. The separation m ≥ k
of the first and last defects grows to m+2. Two ticks after that
the western pair is repaired and the separation differs from m+4.

## Verification

[Charge](../../../Rule30/CouplerStripeForgeCharge.lean) proves
alignment without disturbing the phase code.
[West](../../../Rule30/CouplerStripeForgeWest.lean),
[East](../../../Rule30/CouplerStripeForgeEast.lean) and
[Field](../../../Rule30/CouplerStripeForgeField.lean) give the
finite precursor. [Start](../../../Rule30/CouplerStripeForgeStart.lean)
and [Flow](../../../Rule30/CouplerStripeForgeFlow.lean) derive the pulse,
the generated register and the exact first contact. The
[relative view](../../../Rule30/CouplerStripeForgeView.lean) tracks
all arithmetic readings from that contact.
[Recur](../../../Rule30/CouplerStripeForgeRecur.lean) and
[Result](../../../Rule30/CouplerStripeForgeResult.lean) give both
infinite-orbit theorems.

```sh
lake build Rule30.CouplerStripeForgeResult
python3 -m unittest tests.python.coupler.test_coupler_stripe_forge
python3 -m research.coupler.stripe_forge.coupler_stripe_forge --width 4 --a 9 --b 4 --extra 512
```

The [raw replay](coupler_stripe_forge.py) starts four ticks before
the pulse. It checks the generated input word before looking for
the two repairs and decoding the result. The example above reached
contact after 25,756 ticks of flight on AVX-512. The repairs took
8 and 9 ticks and the sum 13 was present at the eight-pair return
after 44 ticks. Sixty more spacing commands were seen during the
extra sample. The sample is finite. The unbounded recurrence and
arbitrary precision are separate Lean results.
