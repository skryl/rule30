# What failure would force on every register

Fix the order k of the binary feedback register

    v[i+k] = v[i] XOR (v[i+1] OR v[i+2]).

Take k greater than two and let p denote the period under one-place shifts. Call a seed exceptional if **2k does not divide p**.

[Theorem failure_multiple](../../../Rule30/TransitMultiple.lean) proves the following consequence of a negative answer to the [physical action question](../../general/transitivity/README.md).

> There would be one positive integer m, independent of k, such that for every k the number of exceptional k-bit seeds is at most
>
>     (k+1) · (2^(2m) − 1)^q · 2^(k−2mq)
>
> whenever 3mq ≤ k.

Taking q = floor(k/(3m)) bounds the exceptional fraction by

    (k+1) · (1 − 2^(−2m))^q.

Thus failure would require an exponentially small exceptional fraction at **every** sufficiently large order. To establish physical action coverage, it would suffice to find an unbounded sequence of orders where that fraction is bounded below by a positive constant, or even inverse polynomially. [Theorem ordinary_exceptions](../../../Rule30/TransitMultiple.lean) gives the exact finite inequalities needed for each m. No asymptotic estimate for the actual periods has been proved.

This test counts a wider class of seeds than the [odd strided period test](../parity/README.md). For example at order 31 every seed is exceptional, although 395,260,142 seeds have even strided period. A positive answer to the physical action question would still leave the unbounded computation and fixed alarm to construct.

## Why a proper divisor helps

If physical action coverage fails, prefix transitivity fails and there is a word without an odd return. Increase the three word lengths to one common m by fixing extra bits. Write x and y for a pair with no trajectory from x to y and z for a word with no odd return.

For any seed let g = gcd(k,p). Suppose g < k. Every multiple of g can be realized modulo p by a nonnegative number of strides k. Choose such a multiple h in the interval [k/3,k/2] by taking h = g floor((k/g)/2). The period then forbids x and y at any two positions separated by h, with x on the left. Otherwise advancing in strides would exhibit the forbidden transition. A finite light cone makes that transition valid on a finite exterior.

If g = k and 2k does not divide p, the strided period p/k is odd. The word z cannot occur anywhere in the wave. Thus here too we have a forbidden pair, for instance two copies of z at distance mq.

## Counting the exceptions

Use a tag to record either the proper-divisor separation h or the odd-period case. There are at most k+1 tags. Read two strips of mq bits beginning at 0 and at the chosen separation. They are disjoint and both fit inside the seed. For each of the q aligned pairs of m-bit blocks one of the 2^(2m) possibilities is forbidden. All other bits can be recorded verbatim. [TransitPairBound.lean](../../../Rule30/TransitPairBound.lean) constructs the compressed code and proves its injectivity. [TransitDivisor.lean](../../../Rule30/TransitDivisor.lean) proves the separation claim.

## Extra tap spacings

The same bound applies to a larger family, combining any tap spacings d in

    v[i+k] = v[i] XOR (v[i+d] OR v[i+2d]).

A sampled row reads v[s], v[s+d], v[s+2d], and so on. Count distinct k-bit prefixes of these sampled rows across all the chosen spacings and phases with the same order k and 2k not dividing p. A tick of the physical rule shifts the sampling phase by k. Two sampled blocks separated by h are at raw distance hd, still a multiple of g. [Theorem exceptions_physical](../../../Rule30/TransitMultiple.lean) accepts this combined count. Duplicate sampled prefixes count once.

[TransitSpacing.lean](../../../Rule30/TransitSpacing.lean) also gives a direct odd-return test for one individual word. It suffices that two copies occur with separation an odd multiple of g. [TransitTwisted.lean](../../../Rule30/TransitTwisted.lean) gives the same test using raw separations of sampled words.

## Cycle replay

Run the following from this directory.

    c++ -std=c++17 -O3 native/transit_divisors.cpp -o transit_divisors
    ./transit_divisors

[The replay](../../../native/transit_divisors.cpp) checks each ordinary order from 3 through 32 with constant working space. It verifies the listed minimum and first return of every cycle. Distinct minima and the total lengths certify coverage. The last two columns count seeds whose periods are divisible by 2k and the exceptional seeds. Only two orders in this range have any divisible periods.

| Order | Total seeds | Divisible | Exceptional |
| ---: | ---: | ---: | ---: |
| 26 | 67,108,864 | 28,006,368 | 39,102,496 |
| 27 | 134,217,728 | 7,966,134 | 126,251,594 |

These numerical checks are separate from the Lean theorems. The fixed word size m in the hypothetical bound is unknown, so small orders alone cannot disprove it.
