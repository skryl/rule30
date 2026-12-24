# Unary division with a live rear reload

The [test bridge](TWIN_GATED_BUNDLE_CHAIN_PROOF.md) can reload the rear
from zero. A fixed family of these bridges divides a unary input by
any positive integer. The front receives the quotient, added to an
independent accumulator. The rear retains the complemented remainder.
Each possible remainder has a dedicated direct cell sample.

The [periodic divider](TWIN_GATED_BUNDLE_CHAIN_FLOW.md) removes the
input bound for a timed quotient and a direct divisibility bit.

## Operation

Write the divisor as d+1. At each stage the two registers change as
follows, with I and J measured relative to the common padding.

| Rear | New front | New rear |
|---|---|---|
| J positive | I | J−1 |
| J zero | I+1 | d |

The physical word has 4+d selector records, a HOLD and three Turn
records. It uses a fixed preparation phase of 181+11d pulses. Both
branches restore the admission interface. Each extra stage adds
21,796+1,687d cells to the finite initial patch.

For an input a between zero and K, load J = K−a+d. If C of the first
K transitions visit zero, the final rear value is d−a+(d+1)C. It lies
between zero and d. Therefore C is exactly the integer quotient and
the final rear is d minus the remainder. No division or branch choice
is used to compile the input.

## Forward readout

Use K+d bridges. The last d expose every residue. Define L = 2,715+165d
and W = 21,796+1,687d. A single ordinary Rule 30 sample for each
candidate r between zero and d gives

```text
tick = 1 + L r
site = tick + W r + 277
cell is high if and only if the remainder equals r.
```

These contacts appear in reverse stage order. In particular, the
earliest one occurs at tick one. They depend on the prepared patch.
They do not show that a quotient computed later caused an earlier
selection. For initial front bias B, the first low on the following
forward line is the accumulator plus the quotient.

```text
tick = 28 + 15 (B + (1171 + 87d) K + r) + L d
site = tick + W d + 408
```

## Reproduction

```sh
make preload_fast orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide 1
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide 2
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_divide
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideShared
```

The 87,110-cell binary examples start with accumulator zero.
AVX-512 gives (0,1) on the two pins for one and (1,0) for two.
At tick 52,453, site 76,344 the unary output starts low and high
respectively. The signed positions are ordinary sites. The scripts
use inverse sweeps only to prepare the patch.

Additional AVX-512 replays with the accumulator equal to the dividend
used the compact diagonal encoder. For divisor three and inputs
0, 1, 2, 3 the front totals were 0, 1, 2, 4 and the selected pins
were 0, 1, 2, 0. For divisor eight and inputs seven and eight the
front totals were seven and nine and the pins were seven and zero.
These last two patches each had 520,736 cells.

## Scope

Lean proves the transition, division identity, both readouts and
shared periodic backgrounds for arbitrary input bound K and positive
divisor. The input bound sets the number of prepared stages.
The eight-way output is a numerical selector. There is no proof
that a selected appendant is generated and routed to a queue, that
the quotient becomes the next dividend, or that the stages can be
reused indefinitely from one finite patch.
