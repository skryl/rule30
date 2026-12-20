# From state visits to arbitrary register actions

[Lean equivalence](../../../Rule30/TransitCatalog.lean) · [Nine-bit proof](../../../Rule30/TransitNine.lean) · [Replay](transit.py) · [Larger numerical check](../../../native/transit_walk.cpp)

A finite Rule 30 row can realize [all legal actions on four bits](../actions/README.md). Can this be done at **every finite width**, with one fixed exterior per width and the same sampling times for every data assignment?

It is enough to show that for every n there is a finite row where the first n bits in the right-moving frame eventually display every binary word. The state test asks for one actual trajectory. The action test asks for the entire transformation table on all data assignments at once. **Lean proves these two unbounded families of statements equivalent.** The proof gives no bound on how wide the state test must be to obtain a given register width.

The common statement remains open. It concerns finite registers with externally selected read times. Turing universality would still require an autonomous computation with unbounded working memory and a physical halting test.

## Equivalent statements

Let x be a sequence of bits indexed by i ≥ 0 and eventually zero. In the frame moving one site to the right every tick, the map on an exterior is

    f(x)[i] = x[i] XOR (x[i+1] OR x[i+2]).

A prefix means the first n bits for some finite n. Namespace `Rule30.Transit` contains the following theorems.

| Statement | Meaning | Theorem |
| --- | --- | --- |
| `Physical` | For every m one finite exterior realizes all strip actions on m bits. | [physical_iff](../../../Rule30/TransitPhysical.lean) |
| `Transitive` | For any two prefixes, some finite exterior beginning with the first eventually begins with the second. | [coverage_iff](../../../Rule30/TransitEquivalence.lean) |
| `LocalFlip` | For every prefix, some exterior returns to that prefix while flipping one bit placed immediately before it. | [physical_iff_localFlip](../../../Rule30/TransitPhysical.lean) |
| `StateCoverage` | For every n some single finite exterior visits all n-bit prefixes. | [physical_iff_states](../../../Rule30/TransitCatalog.lean) |
| `Catalog` | For every n some finite nonlinear shift register of order k ≥ n visits every n-bit word when sampled after each k shifts. | [physical_iff_catalog](../../../Rule30/TransitCatalog.lean) |
| `Toggle` | At each width one exterior and one tick restore an arbitrary register and raise an extra low target. | [gates_iff](../../../Rule30/TransitSingleCopy.lean) |
| `Gates` | One exterior per width implements every reversible single-target Boolean gate with one spare bit. | [transitive_iff](../../../Rule30/TransitSingleCopy.lean) |

These conditions would imply [single-copy Boolean completeness](../lookup/SINGLE_COPY.md) on the line and every sufficiently large ring. The converse for ordinary completeness is open.

For `Physical`, place the exterior on sites 1, 2, … and the m raw data bits on sites 0, −1, …, 1−m. Fill both remaining tails with zero. The same exterior must work for every assignment to the data bits and every finite control word w. At a tick depending on w alone once the width and exterior are fixed, the bits at t, t−1, …, t+1−m must equal the result of applying w to the original data. The controls referred to here are the two free boundary bits in [Arithmetic.lean](../../../Rule30/Arithmetic.lean).

[Theorem dense_actions](../../../Rule30/TransitActions.lean) strengthens the implication from transitivity. One can prescribe any finite initial prefix of the exterior and require the exterior to show a second specified prefix at every chosen readout. The same extended initial row works for all actions.

## The finite shift register

Choose k ≥ 3, specify the first k bits of v freely and iterate

    v[i+k] = v[i] XOR (v[i+1] OR v[i+2]).

The shift is invertible. The dropped bit is the appended bit XOR the OR of the next two. Hence every seed has a cycle of length at most 2^k from the start. Test the n-bit words beginning at 0, k, 2k, … along this sequence. One successful k and one seed are required for each n. If the period is coprime to k, these starts cover every spatial residue.

On this infinite periodic wave an update by f shifts the data by k. For a horizon T, keeping only the first n+2T bits preserves the first n outputs through T ticks by the light cone. Conversely, take any finite exterior visiting all n-bit words by tick T. Choose k larger than n+2T and use the exterior as the first k bits of the recurrence. Every required visit occurs in the corresponding wave. This proves the equivalence with `StateCoverage`.

### Verified examples

```sh
python3 -m research transit
python3 -m unittest discover -s tests -p 'test_transit.py'
c++ -std=c++17 -O3 -march=native native/transit_walk.cpp -o transit_walk
./transit_walk
```

| Order | Initial k-bit word, low bit first | Period | Output width | Distinct words | Verification |
| ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 1 | 1,839 | 9 | 512 | Lean kernel and Python |
| 31 | 1 | 1,411,571,831 | 26 | 67,108,864 | Separate C++ enumeration |

In both rows the initial k bits are a single 1 followed by zeros. The physical row contains a long prefix of the resulting recurrence. [Nine.states](../../../Rule30/TransitNine.lean) proves the nine-bit result on a clipped row of 3,685 sites. Python checks every tick and finds all 512 words by tick 1,685. The C++ program uses an 8 MiB bitset and checks the period and its coprimality to 31. The corresponding finite row can be clipped to 2,823,143,686 sites. The 26-bit enumeration is outside the kernel.

[Nine.flips](../../../Rule30/TransitNine.lean) proves a stronger return property for every nine-bit word. There is a finite exterior with that prefix which returns **in full** while flipping an added bit. To see why, take a sufficiently long clipped wave. At time 2^L the final L sites must have returned. With L = 9 + 2 × 1,839 the infinite wave has shifted by four residues at that time, changing site zero. A sufficiently long finite clip shares the discrepancy. At the rightmost changed site, the whole exterior to its right has returned. That exterior showed the desired nine-bit word at some earlier time because every spatial offset on the wave sees every word in one period. Starting there transfers the flip to the desired prefix. See [rectangle](../../../Rule30/TransitRectangle.lean) and [Wave.flip](../../../Rule30/TransitWave.lean).

## Why state visits suffice for action visits

The main difficulty is the implication from transitivity to arbitrary action coverage. Write P(x,b) for the bit saying that some time on exterior x realizes the same m-bit action as control word b and visits a specified target prefix. Let s(x) be the pair of control bits at the start of x. Since the joint orbit of the exterior and every data assignment returns exactly, prefixing the next control gives

    P(f(x), b) = P(x, s(x) b).

A positive visit has a finite witness. There are finitely many different action tables at fixed width, so [successive prefix refinements](../../../Rule30/TransitOrbit.lean) give a dense invariant open set D on which all the P values are locally constant.

Suppose some P varies with b on D. Take Boolean differences by appending controls on the other end,

    (d_s P)(x,b) = P(x,b) XOR P(x,b s).

Each difference retains the displayed identity. Any sufficiently long sequence of differences is zero. Indeed, the [action table](../../../Rule30/TransitTable.lean) admits an ordering of bits in which appending a letter changes the first bit c by XOR with a function of the remaining bits and has the same triangular structure on those remaining bits. Every function of the table is a XOR (c AND z) for functions a,z of the remaining bits. Taking differences acts on z by the same differences. If K differences always kill functions of the shorter list, K remove z and another K remove the remaining function. [Tri.kill](../../../Rule30/TransitDifferences.lean) proves this by induction.

Choose a longest sequence retaining variation with b, with result Q. Each d_s Q is independent of b, hence invariant under f. Transitivity makes it constant on D. Denote its value by g(s). At least one value must be nonzero. The two signals beginning in 1 produce the same action, so g(1,0) = g(1,1). Setting h(x) = Q(x,empty) gives

    h(f(x)) XOR h(x) = g(x[0],x[1]).

[Color.trivial](../../../Rule30/TransitCocycle.lean) rules this out. Taking h(0y) XOR h(1y) replaces the right side by g(0,y[0]) XOR g(1,y[0]). Both branches are available on another dense invariant open set. After zero, one or two such differences, any nonzero g of the allowed form gives a label alternating on every tick. The XOR of this label with its one-site spatial shift is invariant, hence constant where both are defined. The label therefore repeats under two spatial shifts. Arbitrary prefix insertion in pairs forces that label to be constant, contradicting alternation.

Thus all P values agree on D. Transitivity gives a target visit from any prescribed initial prefix, and openness lets the initial row be chosen in D. One visit then forces every action to occur. In the other direction, [Controlled.stage](../../../Rule30/Controlled.lean) supplies an arbitrary single-bit toggle, so all actions suffice to send any given prefix to any other.
