# A bound from both ends of the computation

The [Fast Queue](../east/README.md) reads a moving tap. The
[Canal](../overview/README.md) receiver waits at a fixed site. Suppose
a genuine marked tap can influence a bounded receiver on at least
one launch of every positive input, within a computable allowance
plus a fixed fraction of the elapsed ticks. How small can that
fraction be if the mark problem is undecidable?

| Minimum marked tape length | Arbitrary periodic west | Standard Canal west |
| ---: | ---: | ---: |
| 1 | 3/7 | 14713/21853 ≈ 67.33% |
| 2 | 35/39 | 267429/284089 ≈ 94.14% |
| 3 | 291/295 | 1279331/1289327 ≈ 99.22% |

A guarantee **strictly below** a listed fraction yields a finite
decision procedure. The first column of bounds is [Speed](../speed/README.md).
The second uses the specific phase-zero Canal wall ending one site
before the finite patch. In particular a return within two thirds
of the elapsed time plus any effective input-dependent allowance
would suffice to decide the source. Equality and longer delays are
open. This restricts a method of producing the alarm. It says nothing
against a different geometry or computation earlier in the history.

## A periodic strip read backward

Use moving coordinates F(t,i) = x(t,i+t), where x is the actual
space-time diagram. At a doubled strobe T a Queue tap p is the
rightmost mismatch between F(T) and F(0). Let b be the last site of
the periodic initial wall. If p ≤ b, the rows agree over p+1 through
b, a piece of that wall. There are two ways to constrain an
intermediate row.

* **From the start**, [Frontier](../frontier/README.md)
  proves that at tick t the physical western wall remains periodic
  through b − 41⌈(t+2)/129⌉. In moving coordinates subtract t as well.
* **From the return**, read westward. Given a later bit z and two
  already reconstructed eastern neighbors a and c, the earlier bit
  is z XOR (a OR c). Start with all four choices of neighbors.
  On this wall they synchronize after a short prefix. The remaining
  strip then has a unique predecessor up to p+1. At p the mismatch
  survives, since changing z complements the reconstructed bit.

After s inverse steps, the reference bit at distance d west of b is
the original wall at index (d−40s) mod 533. Starting a reverse scan
at the first still known letter and discarding all letters up to
synchronization gives a four-step transient and a cycle of seventeen
steps consuming 147 letters. [The certificate](../../../Rule30/WatchHeadCanalFrontierSync.lean)
checks the four boundary pairs at every visited phase and an
accounting identity. [The invariant](../../../Rule30/WatchHeadCanalFrontierCost.lean)
bounds the total discarded by 147s/17 on every prefix.
[Wake.back](../../../Rule30/WatchHeadCanalFrontierWake.lean) proves that
the discrepancy survives all the way through any such inverse strip.

Choose s = ⌊2890T/21853⌋ and t = T − s. This balances the rates
170/129 and 147/17. If p were too far west, the two descriptions
would overlap both p and p+533. The forward values there are equal.
The backward values differ, because p is the discrepancy and p+533
is ordinary periodic material. No phase assumption about T is
needed. [Frontier.middle](../../../Rule30/WatchHeadCanalFrontierMeet.lean)
obtains the following bound including rounding slack.

~~~text
b + 1 ≤ p + 577 + (24990/21853) T
~~~

## From a spatial bound to a finite source search

Write M = 8^k at command k, P for the strobe period, E for the
initial Queue age and B for the current live tape's launch multiplier.
For its head tap, T = 2PM. At elapsed physical time u we have
u + PE = PMB. The tap is at p+u, and a change there or farther east
can move at most one cell west per ordinary tick.

Let r be the receiver's eastern endpoint, D the allowance,
a/c the promised additional fraction and
R = max(0, r+D+577−(b+1)). A possible response in range requires

~~~text
21853 u ≤ 21853 (R + floor(a u / c)) + 49980 PM.
~~~

If 21853(c−a)B > 49980c, eliminating P leaves

~~~text
8^k ≤ 21853 (cR + (c−a)E).
~~~

The right side is available at installation. Test each source
command through the integer base-eight logarithm of that number.
[Frontier.reduction](../../../Rule30/WatchHeadCanalFrontierSearch.lean)
proves this search decides marked reachability under the stated
positive-input premise. [Frontier.late](../../../Rule30/WatchHeadCanalFrontierBounds.lean)
also excludes a causal response within the allowance for every
later qualifying launch. Neither argument simulates the source
with a stationary physical alarm.

~~~sh
lake build Rule30.WatchHeadCanalFrontierBounds
python -m research watch_head_canal_reverse
python -m research watch_head_canal_reverse --lean | diff - Rule30/WatchHeadCanalFrontierSync.lean
python -m unittest tests.python.watch_head_canal.test_watch_head_canal_reverse
~~~
