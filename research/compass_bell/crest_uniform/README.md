# Four-residue routing for phase drift and growth

[Uniform.Pattern.construction](../../../Rule30/CompassBellCrestUniform.lean)
covers any positive number p of phases and every binary input,
including the empty input. All **unmarked** appendants must share
two residues modulo p, their length L and their number C of ones.
Their actual lengths and populations may differ. The marked
appendant is unrestricted.

The pilot `(10,01,ε)` satisfies these conditions. So do programs
that change phase after each unmarked write and have exponential
growth on silent inputs. The separate [aligned construction](../crest_aligned/README.md)
allows arbitrary populations when unmarked lengths are divisible
by p. These two families are decidable. The unrestricted cyclic
tag problem remains open.

## A phase graph independent of input length

Label each one in a generation with four residues modulo p.

* q is its current phase.
* r is the phase immediately after the entire generation.
* n is the total number of ones.
* j is this one's zero-based index among the ones.

Before the first report, all earlier appends have the specified
residues. If the appendant at q has its t-th one at bit i, that
one's label in the next generation is

```
(r + L j + i, r + L n, C n, C j + t) mod p.
```

[UniformMap](../../../Rule30/CompassBellCrestUniformMap.lean) proves the
ordered successor identity for actual padded frames. A zero or
gap contributes no children. This works even when the length
and population themselves would be expensive to track.

Take all p⁴ labels as vertices. Start with the vertices whose
first coordinate is the mark. At each step admit all predecessors
of the current set in addition to those already admitted. Stop
at the first unchanged set. The resulting number H of distinct
sets is at most p⁴. This finite preprocessing uses only the table.
[UniformPass](../../../Rule30/CompassBellCrestUniformPass.lean) proves that
every eventual first report occurs before generation H.

For each input one record its position, the length, the population
and its index among ones, modulo p. For each of the H layers copy
one membership bit per input one in order. There is no search
for the first successful input record. This encoder uses a
bounded graph and a scan of the initial tape. It never runs the
queue to generate future states.

## Physical installation

The [same deck as the pilot](../crest_pilot/README.md)
pads layer d to `M W^d` slots, with `M = max(1,m)` for input
length m and W the target width. Let K be the sum of these
capacities over the H layers. The patch length is
`694 + 861 (K + m)`, linear in m for a fixed table but potentially
exponential in H. The fixed left and right periods are 143 and 2.

The first successful slot i produces the first `11101` at sites
13 through 17 on tick `11 + 286i` and the first `0011` at sites
−2 through 1 on tick `40 + 286i`. Either detector works alone.
All ordinary ticks are covered. With no successful slot there
is permanent silence. A finite passive reader reconstructs each
live frame by [Scope](../crest_scope/README.md) followed by
external evaluation of the recovered number of source passes.
The local detectors need none of this work.

## Unequal writes

Use `(101000, 1111110000, 101000, ε)` with phase 3 marked. The
two unmarked write lengths are 6 and 10. The populations are
2 and 6. Both residues equal 2 modulo 4.

[UniformExample](../../../Rule30/CompassBellCrestUniformExample.lean)
proves that `10` has exactly `2^d` ones at generation d and
both alarms remain silent forever. On `01`, with identical
length and population, the generated queue marks at command 3.
The first upper and lower signals occur at ticks 583 and 612.
The graph has two layers with 64 and 192 vertices. Both patches
have [21,358 cells](../../../Rule30/CompassBellCrestUniformSize.lean).

```sh
lake build Rule30.CompassBellCrestUniformSize
python -m research compass_bell_crest_uniform 01
python -m research compass_bell_crest_uniform 10 --backend python
python -m research compass_bell_crest_uniform --rules 10,01, --mark 2 100
python -m unittest discover -s tests -p test_compass_bell_crest_uniform.py
```

Use small examples for replay. It explicitly materializes the
padded installation, samples every physical tick within its
finite test horizon and then checks a direct source run.
