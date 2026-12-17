# How many controlled paths would suffice?

[The action coverage problem](../../general/transitivity/README.md) can be stated entirely in terms of cuts in finite graphs. This gives a quantitative test for using externally controlled strips to prove a result about autonomous Rule 30 rows.

For n sites take one vertex per n-bit word. Give every vertex four outgoing edges, one for each choice of the next two bits. For each choice apply

    y[i] = x[i] XOR (x[i+1] OR x[i+2]),  0 ≤ i < n.

Retain parallel edges. Each of the four operations is a permutation, since the old bits can be recovered in order starting at i = n−1. The graph has 2ⁿ vertices and 4 × 2ⁿ edges.

## Two equivalent tests

Choose any r and two r-bit words u, v. The constant C and the starting width N below may depend on u and v. Each test is required for all n ≥ N.

* **Edge test.** Label the vertices zero or one, subject to zero on every word beginning with u and one on every word beginning with v. For every such labeling at least a fraction 1 / (C(n+1)) of all edges must lead from zero to one.
* **Path test.** Find one list of at most C(n+1) choices of the two boundary bits. The fraction of all initial n-bit words that start with u and end up beginning with v must be at least 1 / C. The same list is used on every initial word. Extra bits of a supplied boundary row are ignored.

[TransitWalk.lean](../../../Rule30/TransitWalk.lean) proves each test equivalent to one-sided transitivity, and hence to the [autonomous coverage of all strip actions at every finite width](../../../Rule30/TransitPhysical.lean). The theorems are `Rule30.Transit.Boundary.expansion_iff` and `routing_iff`. Verifying either test for all pairs at unbounded width remains open.

## The growth argument

If u can never reach v on an autonomous row, consider the set D of all finite exteriors that ever show v as a prefix. At width n mark a vertex if **every** finite continuation belongs to D. Write a(n) for the number of marked vertices and b(n) for the number of edges entering this set from its complement.

Every marked vertex has four marked extensions by two bits. In addition, every edge counted by b(n) supplies another marked extension. Indeed, after one autonomous tick that extension has a marked prefix, regardless of all further bits. The edges give distinct extensions, all starting from unmarked vertices. [Theorem growth](../../../Rule30/TransitBoundary.lean) gives

    4 a(n) + b(n) ≤ a(n+2).

Dividing by 2ⁿ⁺² shows that the increments of the marked fraction dominate the entering edge fraction. A lower bound 1 / (C(n+1)) would make the marked fraction exceed one. Lean groups widths n, n+2, …, 3n−2, gaining at least 1 / (3C) per group using only natural-number inequalities.

For the path test, every success must use a zero-to-one edge somewhere. At any particular tick the initial words occupy distinct vertices because every earlier step was a permutation. Thus the number of successes is bounded by the list length times the number of entering edges. A linear length bound and a fixed positive success fraction imply the edge test.

Finally, an autonomous transition from u to v has a finite light cone. For all sufficiently large n a constant fraction of initial words contain that whole cone. They succeed even with the boundary bits set to zero at every tick. This gives the converse.
