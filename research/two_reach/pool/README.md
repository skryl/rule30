# Quadratic physical cost at fixed two-counter table size

`Rule30.TwoReachPoolMachine` gives another exact version of the
[stationary path verifier](../../double/live_paths/README.md). For any ordinary
two-counter table p with M labels, entry q, arbitrary natural inputs
X,Y and finite horizon H, `Reach.Pool.pulse true` proves at every
physical tick t

    fires(t) ↔ t = deadline(q,H) and p halts by H.

The detector is unchanged. Its only possible alarm date and the
entire shape of the initial patch depend on M, q and H alone. With
M fixed the width and date grow at most quadratically in H, while
the construction retains independent table and threshold queries.
The dependence on M is exponential in M log M. The
[disjoint midpoint construction](../overview/README.md) offers a smaller bound
when M is large relative to H.

## Eliminating incompatible guesses

Start with the empty prefix. Extend every survivor by one proposed
move and destination. Keep the extension if its checks are mutually
consistent. The checks are local to three independent kinds of data.

* For each source label, test whether **one instruction** can have
  all of the asserted outgoing edges. The catalog at that label
  has `2M²+2M+1` choices. A WAIT requires HALT and a self-loop.
* For each register independently, among positive tests
  `0 < X+d` retain the smallest d. Among nonpositive tests
  `X+d ≤ 0` retain the largest d. The least natural number passing
  the lower bound must pass the upper bound as well.
* Reserve the final label's HALT flag for the physical verifier.
  The consistency filter never uses this final requirement.

The generator uses no input operands or program entries. It never
enumerates full programs, initial operand pairs or trajectories of
concrete instances. `Pool.feasible_iff` factors compatibility into
the existence of simultaneous witnesses. `Pool.exact_pool` proves
the incremental construction produces all and only those prefixes.
`Pool.member_history` shows that the actual run always survives.
No guess is duplicated.

At H steps at most H unary tests are needed across both registers.
`Pool.footprint` proves each history also occurs with X+Y≤H. Counting
the possible tables and lattice points yields

    T = (2M²+2M+1)^M
    #survivors ≤ T (H+1)(H+2)/2.

Full tables and the triangle appear only in this counting proof.
The next round tries at most 7M candidates per survivor. Python
uses instruction bitsets and four threshold extrema while extending
a prefix. For two labels the exact survivor counts at H=2, 4, 8, 16
are 81, 221, 621 and 1,901 respectively.

## Physical size and causality

Repeated table checks are redundant. A compatible prefix uses at most
two distinct outgoing flags per label. Remove duplicates, pad with
true literals to 2M checks, add the four threshold bounds and finally
test the HALT flag. `Pool.clause_ok` proves equivalence for **every**
actual table and input. The optional full mode keeps all `2H+1`
uncompressed checks, which can be preferable for short horizons.

The Cross packet charges four units per literal, three per join
and four for the final readout. Each unit costs 546 Rule 30 ticks.
For the compact mode the following bounds follow from
`Pool.quadratic`, `Pool.resources` and `Pool.geometry`.

    units  ≤ (8M+23) T (H+1)(H+2)/2 + 4
    extent = 85762 units + 15
    start  = −66 extent
    width  = 72 extent + 102
    date   = 13 extent + 4

The inverse loader can mix queries on the initial tape. A compact
checked delay is also available. `Pool.critical` proves the effect
of flipping one physical site after any number of checks in the unique
actual history. At its last check `Pool.reverse` shows this always
reverses the detector result, including complete silence on rejection.

## A matching lower bound for this method

Drain X to zero, then Y to zero, then HALT. The table has three labels.
For X+Y≤H−2 the exact first halt is at X+Y+2. Distinct input pairs
give distinct histories because counting the positive X and Y debits
recovers both operands. Hence any verifier that requires a full valid
history for every successful case needs at least `H(H−1)/2` such
histories for H≥2, even if it keeps only accepting histories.
`Rule30.TwoReachPoolLower` proves this lower bound. It does not apply
to representations that combine several histories into one test.

## Reproduction and limit

```sh
lake build Rule30.TwoReachPoolCausal Rule30.TwoReachPoolLower
python3 -m unittest discover -s tests -p test_two_reach_pool.py
```

The tests use independent small-instance enumeration as an oracle,
compare the compact and full tests, cover very large inputs, and
replay a compact physical boundary flip. The finite construction
still needs a horizon. `Pool.family` obtains the unbounded source
halting predicate by existence of a successful horizon.
