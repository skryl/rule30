# Counting true formulas on one Rule 30 orbit

The tally compiler accepts any finite list of Boolean formulas with
nonnegative integer weights. At the end, a **single ray** first gives one
high sample for each unit of the weighted sum and then one low. All samples
come from one ordinary run. The low marks the end of the answer, with no
promise about later samples.

For a stationary all-time detector see the [capped tally](TWENTY_THREE_PRIME_TALLY_CAP.md).
A fixed threshold of one on this simpler device takes a single bit. For a general threshold
`m`, the first `m` samples must all be high. This comparison is an external
window test. This result alone gives neither a general threshold in one
raw bit nor an instruction which branches on the computed sum.

## Replay

```sh
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_tally
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_tally \
  --term 'x & ~y' 3 --term '~x' 2 --bit x 1 --bit y 0
python -m unittest tests/python/bobbin/test_bobbin_relay_rail_twenty_three_prime_tally.py
```

The default example counts `2·[~x]+3·[~y]` at `x=0, y=1`. The installer
writes 361,228 cells. The simulator samples through tick 249,382. The first
three samples are `110`, giving the answer 2. The second command above
should give `1110`. The replay uses the fast orbit engine when available.
The formulas can use names, 0, 1, `~`, `&`, `|` and parentheses.

## Accumulating without resetting the pulse count

The [positive formula compiler](../../general/complexity/positive.py) uses
a five-state register and a permutation program. A query is a single
physical input cell or a constant. To negate a variable, the compiler
changes the program around the query. A variable can occur many times.
A given physical cell is a positive copy of only one input or a constant.

For each formula, starting at register 2, the compiler performs three steps.

1. Run the formula permutation. The label is 2 exactly when the formula
   is true.
2. Repeat the existing [Prime Weight](../logic_return/bobbin_logic_return_tail_prime_weight.py)
   instruction `+2` once per weight unit. This instruction adds **one**
   pulse if the register equals 2 and preserves the complete register.
3. Apply the formula with the inverse target permutation. The register
   returns to 2 and the contribution remains in the pulse count.

The inverse formula requires another set of physical input occurrences.
The initial row has zero exteriors. No assignment-dependent evaluation is
performed in laying out the program.

## Cost and interpretation

Let `P` count all permutation commands, including reverse passes, and
`B` be the sum of weights. Let `D` be the sum over formulas of `4^d`,
where `d` is depth in binary conjunctions after expressing OR by Boolean
negation and conjunction. The proof uses `P ≤ 29·D`. Put `W=29·D+B`.

| Resource | Exact or worst-case cost |
| --- | --- |
| Seed width | `8948+9586·P+12940·B ≤ 8948+12940·W` |
| Sample time, index k | `202+6780·P+9144·B+12·k` |
| Sample site | Sample time minus `301+9586·P+12940·B` |
| Time to first low | At most `202+9156·W` |

A polynomial number of logarithmic-depth formulas with polynomial total
weight therefore uses polynomial space and time. Weights are unary in this
cost claim. Reading the answer as a length or checking a window is an
additional output convention. This gives a physical accumulator for NC¹
predicates and leaves a fully internal threshold transfer open.

## Lean

In the namespace ending in `Field.Pair.Prime.Tally` these modules check the
main claims.

- `Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeTally.lean` proves
  formula restoration, safety and exact accumulation with `one` and `all`.
- `...TallyLayout.lean` proves assignment-independent cost, bare literal
  projection, zero exteriors and the depth bound.
- `...TallyOrbit.lean` proves the physical cell law `report`, first low,
  threshold window and resource bounds.
