# Odd returns suffice for every finite action

[Theorem odd_physical](../../../Rule30/TransitParity.lean) reduces finite action coverage on every width to one question.

> For every finite binary word w, can an eventually zero right exterior beginning with w display w again after an odd number of ticks?

A tick is a Rule 30 step in the frame moving one site right,

    F(x)[i] = x[i] XOR (x[i+1] OR x[i+2]).

Only the given prefix has to return. The trailing bits are free to change. Different words may use different tails and times.

The question remains open in general. A positive answer would imply the [prefix transitivity and finite action theorems](../../general/transitivity/README.md). In particular at each finite width a single exterior would realize all the register actions available from free control sequences. This leaves the task of realizing an unbounded machine and detecting its halt by one fixed local test.

## Closing the branch case

[The earlier dichotomy](../columns/README.md) says that if every word has an odd return and transitivity fails, there is an invariant bit e satisfying

    e(x) + e(0x) + e(1x) = 2.

The sum is over integers. The bit is locally determined on a dense open invariant domain, and the equation holds whenever the three terms are defined.

[TransitThirdBit.lean](../../../Rule30/TransitThirdBit.lean) and [TransitParity.lean](../../../Rule30/TransitParity.lean) exclude this last possibility. By density and local readability, choose x with e(x) = 1 such that all extensions through three additional bits are in the domain. Such a choice is possible since among any parent and its two children there is a one. Exactly three of the four grandchildren y = abx have e(y) = 1. Write y* for the remaining grandchild.

For each grandchild put q(y) = e(0y). The extensions 0y and 1y exchange places over Fy precisely when D(y) = y[0] OR y[1] is one. The child labels differ precisely when e(y) = 1. Hence

    q(Fy) XOR q(y) = e(y) AND D(y).

Let r(x) be the XOR of the four q values. The update bijects the four grandchildren of x to those of Fx. Three of the four possible leading pairs have D = 1, so

    r(Fx) XOR r(x) = 1 XOR D(y*).

In the actual exterior z = dy*, the bit d changes by D(y*). Thus d XOR r(x) alternates at every tick. This construction persists under F since the labels are invariant, and is locally readable on a nonempty open set. Take a sufficiently long prefix of z to determine both membership and this bit. Its odd return is impossible.

The reverse direction follows from [odd_return](../../../Rule30/TransitOdd.lean). Without an odd return to a particular word, the parity of a future time of arrival there is a well-defined alternating bit on the open set of points eventually reaching it. Transitivity would make that set dense and exclude such a bit.

## A counting version

Let C(m,n) count n-bit words avoiding m consecutive zeros. [Theorem many_odd_physical](../../../Rule30/TransitOddFamily.lean) gives an equivalent problem. For every m, find some n such that **more than C(m,n) different n-bit words** have odd returns. The same counting threshold applies to any collection of orders of the travelling-wave register

    v[i+k] = v[i] XOR (v[i+1] OR v[i+2]).

An n-bit return in this register means the first n bits recur after an odd number of strides of size k. The order k can exceed n. See [odd_waves_physical](../../../Rule30/TransitOddFamily.lean). Finite light cones transfer the returns between waves and finite exteriors.

The counting argument [bounds the size of a family omitting a word at each offset](../../../Rule30/TransitCapacity.lean). Padding the n-bit words by zeros ensures any offset displaying every m-bit word lies completely inside the n-bit window. A return of the larger word there supplies a return for each desired subword. Conversely, all words returning gives the bound immediately at n = m.

A sufficient condition using complete register periods is [odd_seeds_physical](../../../Rule30/TransitOddFamily.lean). For each m find an order k with more than C(m,k) seeds whose period under strides of size k is odd. If p is the period for one-place shifts, the strided period is p / gcd(p,k). In particular, when k is a power of two, the power of two dividing p must be at most k. Because C(m,mj) ≤ (2ᵐ−1)ʲ, a family of such seeds of full exponential growth rate would suffice.

[The order-32 replay](../columns/README.md) checks all 2³² seeds in C++. Every seed there has odd strided period. This settles the odd-return question through width 32 only. The theorem uses the unbounded quantifier over all widths, so no finite bound on action coverage follows here from a bound of 32 on odd returns.

## Why powers of two cannot make every seed work

The order-32 observation has a strict limitation. [Theorem all_large](../../../Rule30/TransitEvenWaves.lean) proves that **every** register order k ≥ 1,632,310 has a seed of even strided period dividing 34. [Theorem many](../../../Rule30/TransitEvenData.lean) allows n independent raw bits among such seeds whenever 1,065 n + 1,632,310 ≤ k. Thus even periods occur at every sufficiently large power of two as well. This obstruction concerns requiring all the seeds to succeed. The counting threshold still allows exponentially many even periods.

[Two concrete fragments](../../../Rule30/TransitEvenTiles.lean) were found in the graph of 34-bit temporal columns. A vertex stores a column a and its bitwise OR b with the next column to the right. The column c to its left must satisfy c(t+1) XOR c(t) = b(t), with indices modulo 34. When b has even weight, either choice of c(0) works, and (c,c OR a) is the new vertex. A path between a vertex and a time rotation gives a fragment whose boundary phases differ. Lean directly checks the resulting columns against the update rule for every temporal phase.

| Fragment length | Advance in phase |
| ---: | ---: |
| 159 | 5 |
| 302 | 21 |

Choose u copies of the first and w copies of the second. To close a travelling wave we require

    159 u + 302 w = k
    5 u + 21 w ≡ 1 mod 34.

Take w = (467 k + 4,611) mod 5,406, then u = (k − 302 w) / 159. At the stated bound both counts are nonnegative. The first column has distinct bits at phases 0 and 17. If an odd number of strides returned the seed, repeating that return 17 times would force those bits to agree.

One short fragment and three long ones have total advance 68 and length 1,065. Starting this group with a short or a long fragment writes a zero or one at address 55, respectively. The groups have identical boundary phases and can be concatenated in any order before the closing fragments. This yields the independently prescribed bits.
