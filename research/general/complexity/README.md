# Computational complexity in Rule 30

What can one predict from one row, and what does the input encoder
have to do first? The answer changes when a physical row is replaced
by a program, a symbolic pattern, or a family of possible initial rows.

**Turing universality is open here.** The target remains a fixed
local signal on one orbit from a finite change to fixed periodic
backgrounds, equivalent to halting of a universal source. Finite
complexity results test the mechanisms needed for such a proof.

## Problems and evidence

| Problem | Established | Remaining |
| --- | --- | --- |
| Predict one cell after t ticks given 2t+1 initial bits | Outside AC⁰[p] for every fixed prime p, by the projections below and the Razborov–Smolensky bound. Direct simulation is in P. | A stronger lower bound, ultimately P-hardness under logspace reductions. |
| Compare a count to a threshold | [One fixed 17-cell detector](../clock_limit/README.md) on two possible blocks per bit signals exactly when the count is at most k. This includes the complement of strict majority. | Compose threshold gates at polynomial cost. A single threshold does not implement all of TC⁰. |
| Execute a width-five branching program | [Quint](../lamp_stop/QUINT.md) realizes all permutations, nine actions each at 30 ticks per action. This covers NC¹ at the program level. | The compact installer can mix several inputs. Obtain polynomial cost with a weak input map and a raw answer. |
| Query arbitrary finite functions | [A literal selector](../lookup/SELECTOR.md) accepts every arity with copies of address bits. The [binary encoder](../lookup/ADDRESS.md) needs each address bit once and emits the corresponding pulse count. | A full truth table has exponential size in the address width. A compact circuit simulation needs another strategy. |
| Space-bounded iteration | Predicting a bit of a finite ring at a binary-encoded time is in PSPACE. Store the current ring, the next ring and a binary clock. | A compact configuration that repeatedly executes its own instructions. PSPACE-hardness is open here. |
| Unbounded halting | [A bounded test](../../two/barrington/README.md) accepts a chosen horizon. The [fixed universal source](../../track/spool/forecast.md) has a stop bit. | The same Rule 30 orbit must maintain the working memory, choose further instructions and trigger its own alarm without any advance horizon. |

These questions have different resources. They do not form a list of
known strict containments. In particular the input here is the entire
local dependency cone, **not** a single integer specifying time on
the one-live-cell orbit. An existential or quantified question about
many initial rows must be stated separately from ordinary prediction.

## A fixed-cell prediction lower bound

Let PRED(t) send a word of length 2t+1 to the central bit after t
Rule 30 updates. Bits beyond the word cannot influence that answer.
For every n ≥ 0, the same value t = 432n + 430 works for two
reductions. Only the assignments to a set of fixed input positions
change. A projection supplies either a constant or one input bit at
each position, with no combinations computed in advance.

| Property | Parity | Nonzero modulo 3 |
| --- | --- | --- |
| Command block for x | x00 | xx0 |
| Raw sites for bit j | −33 − 636j | −33 − 636j and −245 − 636j |
| Raw output | Number of ones is odd | Number of ones is not divisible by 3 |

Start with a fixed template in sites −636n − 651 through 0. Both
exteriors are blank. At tick t, read site −204n − 221. To use the
central-cell convention, take the 2t+1 bits around that site. This
requires only adding fixed zeros. The precomputed part of the
[executable template](residues.py) has a 32-cell header followed by
a repeated 212-cell word, clipped to length. All variable sites
contain the original bits, including the repeated bits for modulus 3.

The [three-state stream](../../bobbin/relay/TWENTY_THREE_PAIR_TRIO.md)
starts at 0. A zero command takes 0, 1, 2 to 2, 0, 1 respectively.
A one command swaps 0 and 1. Three zeros do nothing. In execution
order, 100 swaps 0 and 2, while 110 applies a three-cycle. The first
stream therefore visits 0 and 2 according to parity. The second
returns to 0 exactly at multiples of three. Append 000 to cover the
empty word. A single ordinary cell indicates that the state is
nonzero. All measurements are after initialization, with no edits.

* [Residue accumulation](../../../Rule30/ComplexityResidues.lean)
  proves the state invariant and fixed raw result.
* [Finite projections](../../../Rule30/ComplexityProjection.lean)
  proves the exact pin coordinates, that all other cells are fixed,
  and correctness after clipping. The upper and lower exteriors are
  identical for both tasks.
* [Tests](../../../tests/python/general/test_complexity_residues.py)
  compare the physical template to the independent command installer,
  change each input in isolation and replay complete finite orbits.

For any fixed prime p, suppose PRED had polynomial-size,
constant-depth circuits with unbounded fan-in AND, OR, NOT and MOD p.
Wire the above projection into such circuits. For odd p this gives
parity, and for p = 2 it gives nonzero modulo three. In either case
the resulting families have polynomial size and constant depth in n.
The [Razborov–Smolensky lower bound](https://doi.org/10.1145/28395.28404)
for distinct primes rules this out. Complementing a final gate does
not affect that argument. This is a deduction using the cited theorem.
Lean checks the Rule 30 part. This separation does not address ACC⁰
with arbitrary composite moduli or general threshold circuits.

The quadratic-time upper bound is immediate by evaluating t shrinking
rows, storing just two at once. A unary time bound also permits this
algorithm. With binary time the cone can be exponentially longer than
the clock, so the input representation must be specified.

## Why five states matter

[Barrington's theorem](https://doi.org/10.1016/0022-0000(89)90037-8)
identifies nonuniform NC¹ with polynomial-length bounded-width
branching programs, and width five suffices. Quint implements all
120 permutations. A formula of logarithmic depth has a polynomial
length program. The [formula receiver](../lamp_stop/QUINT_FORMULA.md)
can report a positive answer at a fixed location and is otherwise
silent. However a backwards packing stage combines several commands
in the starting row. A separate [independent-input construction](../../bobbin/relay/TWENTY_THREE_PAIR_FIVE.md)
has a much larger physical cost. To transfer a class lower bound to
raw prediction, the same construction must meet both the input
restriction and the cost bound.

## Replay

```sh
make orbit_fast
python -m research.general.complexity.residues 10111
python -m unittest tests.python.general.test_complexity_residues
lake build Rule30.ComplexityProjection
```

For 10111 the result is low for parity and high for nonzero modulo
three. The replay uses the accelerated kernel when available. The
compiler loads the individual bits. The reference popcount is used
only to check the result after the run.
