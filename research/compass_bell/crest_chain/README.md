# Arbitrarily late first reporting generations

[Chain.certified](../../../Rule30/CompassBellCrestChain.lean) proves the
[aligned examples](../crest_aligned/README.md) for every depth d.
The table has d+2 phases, starts at zero and marks the last phase.
Phase zero appends two full blocks with a one at position zero.
Phase i from 1 through d appends a full block with a single one at
position i+1. The marked rule appends the one-letter word `1`.

The two inputs are `11` and `10`, each followed by d zeros.
[ChainOrbit](../../../Rule30/CompassBellCrestChainOrbit.lean) proves that
phase zero doubles its descendants at every complete pass.
The second input never marks and has exactly `2^k (d+2)` actual
queue symbols in generation k. The first input has one additional
line of descent. That one reaches the mark in generation d.
For d positive this is a generated symbol.

[ChainCommand](../../../Rule30/CompassBellCrestChainCommand.lean) counts
actual commands, ignoring frame padding. The first marked command is

```
(2^(d+1) + d - 2) (d+2) + d+1.
```

[ChainSignal](../../../Rule30/CompassBellCrestChainSignal.lean) proves that
the first `11101` at sites 13 through 17 occurs at tick
`11 + 286 ((d+2)d + 1)`. The first lower `0011` is 29 ticks later.
Both tests are continuously enabled and permanently quiet on the
second input.

The physical times are quadratic in depth while the source command
count is exponential. The compiler uses reachability in a graph of
d+2 phases. It compares complete generations, with no simulation of
each intervening command asserted.

```sh
lake build Rule30.CompassBellCrestChain
python -m research compass_bell_crest_aligned --chain 12
```
