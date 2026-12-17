# Unbounded silent queues and arbitrarily late generated marks

[Growth.certificate](../../../Rule30/CompassBellCrestGrowth.lean) uses one
fixed detector for a family of three-phase tables. For each integer
q ≥ 0 set the source appendants to

```
phase 0     1
phase 1     1
phase 2     01 followed by q copies of 101
```

Start in phase 0 on **any finite binary tape**. Mark a one at phase
1. An exhausted queue is silent. The detector reads `11101` at
sites 13 through 17 every ordinary tick, starting at zero. It agrees
with the mark on each live comparison row and fires on no earlier
row. The alternative detector `0011` at sites −2 through 1 has the
same eventual answer and first fires 29 ticks later.

## What grows

[Growth.growing](../../../Rule30/CompassBellCrestGrowthBase.lean) proves that
a tape of n ≥ 1 intact triples `101` contains **n+kq triples** after
3k commands. It never empties and never marks. For positive q there
is no bound on its length. [Growth.fullRow](../../../Rule30/CompassBellCrestGrowth.lean)
relates arbitrarily large actual source states to physical rows on
this one silent trajectory. Each related row determines a unique
source configuration.

For 0 ≤ i < n replace just the first symbol of triple i by zero.
The tape has the same initial length and no marked input.
[Growth.produced](../../../Rule30/CompassBellCrestGrowthRange.lean) gives the
first marked command and its complete generated queue. With commands
numbered from zero, the times are

```
first mark     3 (n + i (q+1)) + 1
first 11101    11 + 286 (n+i) (q+1)
first 0011     40 + 286 (n+i) (q+1)
```

For example at q = 2 on input `101101001`, the first mark is command
28. The two first detector hits occur at 4,301 and 4,330. The input
`101101101` stays silent. Its queue already reaches 141 symbols in
the finite comparison through tick 8,048.

## Installation and comparison

[Growth.expand](../../../Rule30/CompassBellCrestGrowthExpand.lean) keeps each
complete input triple xyz and follows it with q copies of z0z. It
leaves a final incomplete triple unchanged. At fixed q every symbol
of this expanded word is an input bit or a fixed zero. The
[Ribbon encoding](../crest_ribbon/README.md) then applies its
two-pass transformation for the base table. That step retains
first-generation appendant types and handles alignment. No trajectory,
first mark index, inverse trace or launch schedule is supplied.

For original length m the patch starts at 9, has length
`4647 + 1606 (m + 3 floor(m/3) q)`, and uses fixed periods 143
and 1. For passive state comparison at command j put k = floor(j/3).
The physical tick is

```
286 (k + q min(k, floor(m/3))) + 11 (j mod 3).
```

The comparison gaps lie between 11 and 264+286q ticks. The detector
has no access to the cadence. Site 17 at each live phase-one
comparison reads the actual source head, with exhaustion read as
zero. [Growth.pin](../../../Rule30/CompassBellCrestGrowthSimulation.lean)
includes the same one-cell counterfactuals as Ribbon.

## Why the expansion works

A complete unmarked input triple writes exactly what its expanded
triples write on the base table. The two queues can diverge later.
Each generated remainder is a concatenation of `1` and `01` tokens.
A leading token pair `1`, `01` returns one intact triple on the base
table and q+1 on the growing table. All other first pairs lead to a
mark one command later. A final unpaired token also leads to a mark.
[GrowthTail](../../../Rule30/CompassBellCrestGrowthTail.lean) allows arbitrary,
independent counts of previously returned triples on the two sides.
[GrowthEdge](../../../Rule30/CompassBellCrestGrowthEdge.lean) checks all short
endings. [Growth.comparison](../../../Rule30/CompassBellCrestGrowthCompare.lean)
then proves exact first-mark agreement after the time adjustment.

The unbounded part of these queues is repetitive and compressible.
The uniqueness proof can use the entire row and the moving rightmost
marker. It does not decode arbitrary independent work symbols from a
growing region. This family has a finite-state pre-mark description.
A detector for a universal source remains open.

## Replay

```sh
lake build Rule30.CompassBellCrestGrowth
python -m research compass_bell_crest_growth 101101001 --rate 2
python -m research compass_bell_crest_growth 101101101 --rate 2
python -m research compass_bell_crest_growth --rate 3 --all 4
python -m unittest discover -s tests -p test_compass_bell_crest_growth.py
```

The replay scans both patterns on the entire finite cone, then runs
the actual growing table directly. At each comparison it checks the
physical detector and the phase-one head. The infinite silent claim
uses the Lean proof.
