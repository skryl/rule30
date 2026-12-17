# How much space can one exterior need?

A register of m bits moving right at speed one can be driven by two external bits per tick. [Finite action coverage](../../general/transitivity/README.md) asks whether a single finite Rule 30 exterior can realize *all* the resulting transformations, each at some time, uniformly over all initial data. Its existence for arbitrary m remains open.

[Theorem thirteen](../../../Rule30/TransitCost.lean) gives one scale for the problem. A single exterior covering all actions on a **13-bit register** needs **at least 4,076 sites** to the right before the blank tail begins. This does not apply to realizing one chosen action or testing a particular input.

The [general bound](../../../Rule30/TransitCost.lean) uses N for the combined length of the register and exterior. For m ≥ 2 it gives

    2^(m−1) ≤ N + floor(log₂ N) + 4.

Two ingredients produce this bound.

## Two scratch bits for any truth table

The [compact compiler](../../../Rule30/TransitCompiler.lean) takes any Boolean function of the first n inputs. The target is at index n+2, counting from zero. Under freely chosen controls it XORs the function into the target and restores every other bit. The two intervening cells can start in any state. Their number is independent of the function and of the depth of a formula for it.

For the induction step let f depend on bits 0 through i. Write p for bit i one inverse zero-boundary tick earlier. It equals the current bit i XOR a function of the preceding bits. Let s be the XOR of the two restrictions of f obtained by setting bit i to zero and one. Then

    f = b XOR (p AND s)

where both b and s depend only on bits before i. Indeed toggling bit i changes f and p AND s by the same amount. The induction hypothesis can toggle bit i+2 by either b or s. The [controlled gate library](../../../Rule30/Controlled.lean) gives a toggle on bit i+3 controlled by p AND bit i+2. Apply the s gate and this controlled gate twice in alternation. Bit i+2 is restored and the target gains p AND s. A controlled copy with the b gate adds the other term.

At width m = k+2 choose a separate truth table on j inputs for each target j+2, with 0 ≤ j < k. Apply these programs in descending target order. Every table sees its original inputs. The sum of the table lengths is 2ᵏ−1 bits. [Theorem distinct](../../../Rule30/TransitCost.lean) proves that different choices give different transformations.

## Shorter periods from binary differences

Use the moving right frame with eventually zero exterior and synchronous update

    F(x)[i] = x[i] XOR (x[i+1] OR x[i+2]).

For every N ≥ 1 all N-bit words return together after 2^q ticks, where

    2 q ≤ N + floor(log₂ N) + 2.

[TransitDegree.lean](../../../Rule30/TransitDegree.lean) uses the binary time difference Df(t) = f(t+1) XOR f(t). A column has degree at most a if the difference of order a+1 vanishes. OR of two columns adds their degree bounds. A difference of order P = 2^h compares samples P ticks apart. Hence two columns with degree below P repeat after P ticks, as does their OR.

Suppose the first two columns have degrees at most P−1−r and P−1 respectively. Prepending a bit gives a new column whose difference is the OR of those columns. Its degree is at most P. We have two options.

* Raise the period bound to 2P for this single new bit. The leading degree is now at most 2P−1−(P−1).
* When r ≥ 1, prepend two bits before raising the bound to 2P. The second new column has degree at most P + (P−1−r) + 1 = 2P−r. This uses only one of the r spare units.

[TransitDyadic.lean](../../../Rule30/TransitDyadic.lean) applies these steps uniformly to all words, including every suffix. Starting with a single-bit extension at period P, we can take P−1 consecutive two-bit extensions. The first length limits are 0, 1, 4, 19 and 4,114. For N between the jth and (j+1)st limits, starting the indexing at zero, [theorem interval](../../../Rule30/TransitDyadic.lean) gives the sharper bound 2 q ≤ N + j + 2. The next limit after 4,114 exceeds 2^2060.

## Putting the counts together

All 2^q time indices together must distinguish the 2ᵏ−1 independently programmed truth-table bits. [Theorem cost](../../../Rule30/TransitCost.lean) proves q ≥ 2ᵏ−1 by reducing every candidate read time modulo the common period and applying the pigeonhole principle. Taking k = 11 gives q ≥ 2,047. If 4,075 exterior cells were enough, allowing 13 more data cells gives N = 4,088. The sharper bound then gives 2 q ≤ 4,093, a contradiction.
