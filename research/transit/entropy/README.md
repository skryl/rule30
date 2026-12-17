# Counting physical actions across all exteriors

Can the union over many starting rows say anything about the actions available on a **single** row? [Theorem abundant_iff](../../../Rule30/TransitEntropy.lean) gives an exact counting criterion.

Let A(n) be the total number of actions available from externally controlled words on n bits. [The exact count](../actions/README.md) is

    A(n) = 2^N
    N = floor(log₂(n−1)) + (2^(n+1) − 2 + n + floor(n/2)) / 3

for n ≥ 2. Let S(n) count the distinct actions actually seen on a width-n strip, pooling all finite right exteriors and all times. Each action is a full truth table on all initial strip values.

If [physical action coverage](../../general/transitivity/README.md) fails, [failure_entropy](../../../Rule30/TransitEntropy.lean) proves that some fixed m > 0 works for every d ≥ 0 in

    S(m+d+1) / A(m+d+1) ≤ (1 − 2^(−m))^(2^d).

The relative fraction would therefore shrink doubly exponentially with width. In particular, to prove full coverage it would suffice to show that the pooled count achieves the same leading coefficient 2/3 as the unrestricted count in log₂ S(n) / 2ⁿ along an unbounded sequence of widths.

The exact criterion uses no logarithms. For every m > 0 find some d and enough distinct actions from any collection of exteriors to violate the displayed inequality. Conversely, full coverage gives this by taking d = 0. No proof that the pooled count reaches the required threshold for every m is known.

## How the penalty multiplies

If coverage fails, there are two m-bit words x and y with no physical transition from x to y. Consider a strip of n = m+d+1 cells. Test its action on 2ᵈ initial states. Use every possible assignment to the d cells nearest the boundary, put a fixed bit in the next cell, and place x in the remaining m cells. Each recorded m-cell output must avoid y. Otherwise attaching that initial strip to its exterior would give the forbidden transition. [TransitSampleTable.lean](../../../Rule30/TransitSampleTable.lean) proves this with the physical bit order.

Save that vector of outputs. It has at most (2ᵐ−1)^(2^d) possibilities. Now replace all recorded outputs by any prescribed m-bit values, independently. This is always possible among the freely controlled actions. At each of the m output cells add a toggle depending only on the first d input bits. Its value at each address is the desired value XOR the old value. The intervening cell means these toggles are all admissible in the [action classification](../actions/README.md). No claim is needed that the modified table comes from a physical exterior.

The modified table reveals every replacement value by evaluating the 2ᵈ tests. Together with the saved old values it determines the added toggles on **every** input and hence the entire original table. [TransitReplace.lean](../../../Rule30/TransitReplace.lean) proves this recovery. Counting the pairs before and after the modification gives

    S(n) · 2^(m · 2^d) ≤ A(n) · (2ᵐ−1)^(2^d).

This counts all actions from all exteriors without assuming that they can be composed in any order.
