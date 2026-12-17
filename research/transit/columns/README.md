# One column, invariant labels and cycle counts

[Prefix transitivity](../../general/transitivity/README.md) asks whether every finite bit pattern can be followed by any other on one autonomous Rule 30 row. We work in the frame moving one site right per tick, where

    F(x)[i] = x[i] XOR (x[i+1] OR x[i+2]).

The exteriors x here have finite support on sites i ≥ 0. The following tests concern coverage of all finite register actions. This leaves a further problem of constructing a single autonomous machine with unbounded memory and a physical stop test.

## Count just the zeros

For each finite prefix w, look for an exterior starting with w that shows w again after t ticks. Count the zeros seen at site 0 from time 0 through time t−1.

**Theorem.** Being able to make this count odd for every w is equivalent to prefix transitivity, hence also to coverage of every action table at every finite width. The theorem does not require the exterior to return in full. See [odd_zeros_iff](../../../Rule30/TransitZeroCount.lean).

A zero controls the difference between two test registers. Give them distinct first bits and identical second bits. Under a common boundary the first bits remain distinct. The second bits change from equal to different, or back, exactly when site 0 of the exterior shows a zero. Thus full action coverage at a specified return prefix implies the odd count by the action theorem.

For the harder implication, call a point x **split** if some invariant label distinguishes 0x from 1x. A label here has values determined by finite prefixes on a dense, open, invariant domain. Both points must be in the domain. A failed prefix-to-prefix transition forces a split somewhere. One can use the label recording whether a target neighborhood is ever reached.

There must then be a point y where **both** extensions 0y and 1y split. Otherwise each split point forces a split at its parent by testing membership in the open splitting set. Repeatedly deleting bits from an entire cylinder of split points would eventually make every point split.

Over a nearby y a single invariant ranking distinguishes both pairs. Rank comparisons define a bit q(x) on an open set. It changes by x[0] OR x[1] on a tick because this is precisely when the two extensions exchange places. The difference q(0y) XOR q(1y) therefore changes by 1 XOR y[0]. A neighborhood where the difference is fixed cannot have a return with an odd zero count.

## A separate dichotomy

The [subsequent parity proof](../parity/README.md) shows that odd
returns alone exclude the second obstruction. The dichotomy below
is an intermediate step in that equivalence.

[Theorem dichotomy](../../../Rule30/TransitDichotomy.lean) gives a second equivalent test. Transitivity holds exactly when both statements below hold.

1. Every finite prefix has some odd-time return.
2. There is no invariant binary label e on a dense open invariant domain with the following rule whenever all three values are defined.

       e(x) + e(0x) + e(1x) = 2.

   This is ordinary integer addition. A zero has two one children. A one has one child of each kind.

Here is why this specific rule appears. Four split grandchildren allow a second binary difference of the rank comparison. It alternates at every tick. Odd-time returns exclude this case. Write E for the splitting set and B for the set of points with both children in E. On the dense open domain where membership of both sets is locally readable, let g be the sum of their two indicators.

If the children differ in membership of either set, their parent splits. Both children cannot be in B, by the four-grandchild argument. Consequently the sum of g on both children is at most twice its value on their parent. At any point of minimum g, both children must have that minimum whenever both values are readable. Density lets one approximate and prepend a desired bit repeatedly. Every cylinder then contains a minimum point, so g is constant. A split somewhere excludes zero, and the four-grandchild condition excludes two. Thus g is one. The indicator of E now satisfies the displayed rule.

[TransitBranch.lean](../../../Rule30/TransitBranch.lean) proves the minimum argument using prefix neighborhoods alone. No measure assumption on the exceptional boundary is needed.

## How many distinct words suffice?

Take the invertible shift register of order k ≥ 3 given by

    v[i+k] = v[i] XOR (v[i+1] OR v[i+2]).

One Rule 30 tick advances by k positions. Let C(m,n) be the number of binary words of length n avoiding m consecutive zeros. For m ≥ 1 the initial values are 2ⁿ for n < m. From n = m onward each value is the sum of the preceding m values.

Suppose an ensemble of rows omits one m-bit word at every offset. The missing word may vary with the offset. Then the ensemble has at most C(m,n) distinct prefixes of length n. Indeed, code a prefix by the first place it differs from the current missing word, and restart at the next bit. [TransitCapacity.lean](../../../Rule30/TransitCapacity.lean) checks an injective code with this bound.

This gives three sufficient conditions. Each is required for every m ≥ 1. The register order may depend on m.

* [Long cycle](../../../Rule30/TransitRich.lean). Some order k has a cycle of length greater than C(m,k) when stepped **k places at a time**.
* [Few cycles](../../../Rule30/TransitFew.lean). Some order k has b ordinary one-place cycles in total and b k C(m,k) < 2ᵏ. Each ordinary cycle decomposes into at most k strided cycles.
* [Many good columns](../../../Rule30/TransitColumns.lean). Call a wave good if each position has an odd number of zeros along a period when advancing k places at a time. For some n, good waves together give more than C(m,n) different initial n-bit words. These waves may have different orders.

For the first two conditions, at some offset on one strided cycle every m-bit word occurs. For the last, each desired m-bit word occurs somewhere on some good wave, providing its odd zero count. In each case one can cut the required finite light cones out of the waves.

[Theorem cap_gap](../../../Rule30/TransitGap.lean) gives C(m,mj) ≤ (2ᵐ−1)ʲ. A subexponential bound on the total number of ordinary cycles along an unbounded sequence of orders would suffice. **That route is ruled out.** [TransitShortOrbits.lean](../../../Rule30/TransitShortOrbits.lean) proves that the register has exponentially many short cycles. For every k ≥ 1,020, there are n bits of free data with 31 n ≥ k − 1,020, whose 2ⁿ distinct k-bit seeds all return within 15 k single shifts. Hence every cover by b ordinary cycles satisfies b (15 k) ≥ 2ⁿ. The long-cycle, block-count and column-parity tests stay open.

[TransitTiles.lean](../../../Rule30/TransitTiles.lean) gives two interchangeable 31-site blocks of 15-bit temporal columns, a 33-site padding block and a 30-site closing block. The closing block joins the next temporal phase. Up to 30 padding blocks suffice to reach any required width because 31 and 33 are coprime. The last physical bit of each data block at time zero is exactly the freely chosen input. [TransitTileWave.lean](../../../Rule30/TransitTileWave.lean) checks the whole wrapped recurrence for every data word.

An exact equivalent test allows n-bit blocks of a strided cycle of order k with n independent of k. For each m some such family of blocks must exceed C(m,n). See [rich_iff](../../../Rule30/TransitRich.lean).

## Finite replay

Run the following in the project root.

```sh
python3 -m research transit_columns
python3 -m unittest discover -s tests -p 'test_transit_columns.py'
```

| Order | Ordinary cycles | Longest strided cycle | Seeds on good waves |
| ---: | ---: | ---: | ---: |
| 9 | 4 | 400 | 512 |
| 11 | 6 | 1,839 | 108 |
| 16 | 10 | 15,045 | 54,781 |
| 19 | 12 | 354,490 | 503,075 |

These are finite Python enumerations. None of the unbounded sufficient conditions above has been established for all m.

The optional [larger replay](../../../native/transit_cycles.cpp) checks a complete list of cycles at orders 31 and 32. The listed representative of each cycle must be its least state, every claimed period ends at the first return, and the periods must sum to 2ᵏ. Distinct minima ensure disjoint cycles. The check uses constant working memory and takes several billion register steps.

```sh
c++ -std=c++17 -O3 native/transit_cycles.cpp -o transit_cycles
./transit_cycles
```

| Order | Ordinary cycles | Seeds on good waves | Seeds with odd strided period |
| ---: | ---: | ---: | ---: |
| 31 | 16 | 1,616,270,479 | 1,752,223,506 |
| 32 | 24 | 1,810,074,110 | 4,294,967,296 |

At order 32, every seed returns in an odd number of strides. Thus every prefix through 32 bits has an odd-time return. [Theorem all_odd](../../../Rule30/TransitColumns.lean) verifies the implication in Lean. The numerical hypothesis is checked separately in C++. This covers only the first part of the dichotomy at these finite widths. At order 31, seed 1 is on a good wave. Combined with the [26-bit enumeration](../../general/transitivity/README.md), this supplies odd zero counts for all 26-bit prefixes.
