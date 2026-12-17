# Mixed 2→3 and 3→2 quotient instructions in one orbit

[Rule30.DoubleLiveRouteMix](../../../Rule30/DoubleLiveRouteMix.lean) covers
**every finite program** whose labels halt, try 2→3, or try 3→2.
A successful order replaces X by A·(X/D). A failed order restores
the entire original X. Either outcome may jump to any label. The
[ordinary two-register expansion](../../../Rule30/TwoQuotient.lean) uses Y as
scratch space and returns it to zero before each new order.

The observer starts with the capacity, number of labels, and initial
label. It reads both the program and operand from the same unedited
Rule 30 orbit. Each conditional debit and each actual divisibility
decision has a physical test. The two target labels appear separately
in the program header. The divisibility bit at site 1 selects the exit.

**Halt is sampled.** At a selected program line the same 67-site
word appears at offset +59 exactly for a stop instruction. Unvisited
stop lines also have their own matching headers. Looking for the word
at arbitrary times would give false positives. The observer selects
the query times from preceding physical readings. This is a different
guarantee from the [all-tick detector for modular transfers](../live_mod/README.md).

## Why a finite horizon suffices

Let m be the capacity and L = floor(log₂ m), using L = 0 at m = 0.
Factor a positive input into 2^i·3^j·c, where c is coprime to six.
On either branch c and i+j are invariant. A success exchanges one
factor of two for a three or vice versa. A failure does nothing to
the value. There are at most i+j+1 possible amounts, with i+j ≤ L.
Zero stays zero. Thus for D labels, **D(L+1)** macro queries suffice
for halting even on programs with nonterminating cycles. The Lean
proof finds a repeated control-and-amount state and proves that every
later visit already occurred before the horizon.

## Physical geometry

Set S = 2·6^L. Each macro frame repeats the same complete program
header and *two identical* raw unary words at length S·n, padded to
S·(m+1) positions. The data train is independent of the program and
the other train independent of n. Neither train uses the instruction
path. Each position spans 128 ticks.

Index r begins at L. The current unit U = 2·2^r·3^(2L−r) obeys
U·X = S·n. A positive 2→3 success increases r by one, a positive
3→2 success decreases it by one, and other cases preserve it. Every
reachable index lies between 0 and 2L.

* In the first scan, after i debits query position U·i. The probe on
  sites −123, −57 and −121 distinguishes X−i positive from zero.
* At zero, site 1 after 128·(2r+D₀−2)+58 ticks tests divisibility
  by D₀, where D₀ is 2 or 3. The fixed ruler includes both tests
  for every legal index. All possible taps fit before the next scan.
* In the second scan use positions U·(rem+D₀·i), where rem is the
  remainder in the finite instruction pointer. The same probe checks
  the remaining Y. Each positive debit pays A ordinary increments on
  success and D₀ on failure. The partial remainder is restored first.

The [source prefix proofs](../../../Rule30/DoubleLiveRouteMixScan.lean)
locate the exact count and values of each ordinary X and Y debit.
`Ready.command` combines both scans and dispatch, and
`Ready.configuration` links every macro to the actual source orbit.
`Mix.correct` equates halting with the sampled test on a finite
installation. The observer tracks the label, index and frame and
locates the end of a scan. The signed index is external and the
horizon is finite.

## Checks

In the four-label example with initial X=2, the physical orders grow
to 3, shrink to 2, fail a further attempt to divide by 3, then halt
on label 3 at tick 39227. The cyclic three-label example, on the
same amount, alternates 2 and 3 forever. Its unused stop header is a
concrete reason the sample schedule matters.

```sh
lake build Rule30.DoubleLiveRouteMix
python3 -m research double_live_mix 2
python3 -m research double_live_mix 2 --cycle
python3 -m unittest discover -s tests -p 'test_double_live_mix.py'
```
