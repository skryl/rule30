# An eight-tick warning at an intact station

Watch seven cells on every ordinary Rule 30 tick. Starting with one
complete spare [Canal](../../watch_head_canal/overview/README.md) link, their first match
is **exactly eight ticks before** the first contact at the receiver.
If the receiver stays quiet, the match never appears.

```text
site   −5  −4  −3  −2  −1   0   1   2   3   4   5
mark    1   1   1   0   1   0   ·   ·   ·   ·   1
                              └─ 01 eight ticks later
```

Use the Canal field through site 41 in any phase and leave every
higher site free. Site zero is the receiver. Its contact is `01`
at sites 0 and 1. The six sites on the left identify phase three
of the intact station. The single high at site 5 predicts contact.
Neither test uses the tick number or the sender's distance.

For example, the standard packet starting at 41, 82 or 123 sends
the warning on tick 121, 250 or 379 respectively. First contact is
on tick 129, 258 or 387. The [proof](../../../Rule30/CanalAncestryEightFace.lean)
also covers arbitrary eastern data, with no packet assumption.

## Why the extra link works

The more general result starts with the field through zero alone.
Suppose the first t ticks are quiet and the phase at tick t is three.
For every t ≥ 32 the bit at site 5 equals the actual bit at site 1
eight ticks later. By the [phase constraint](../ancestry/README.md) there
is no intervening contact. Thus this bit is high exactly when the
first contact is at t + 8. One spare link keeps the sender's data
outside the relevant light cones during startup.

## Prediction and control

The rows below start with a Canal wall through zero. The eastern
integer begins at site 1, lowest bit first, followed by zeros.
Site 5 is high on each indicated tick t. The final column comes
from a separate copy with only site 5 cleared at that instant.

| Phase at startup | Eastern word | t | Site 1 at t + 8 | After the edit |
|---|---|---:|---:|---:|
| 11 | `0x10e76cf6de` | 31 | 0 | 0 |
| 10 | `0xf5826774` | 32 | 1 | 1 |
| 10 | `0x23be7bcc` | 32 | 1 | 0 |

The [first example](../../../Rule30/CanalAncestryEightSharp.lean) makes
the cutoff sharp. Both other ordinary runs first contact at tick
40. Clearing the warning bit can leave that reading unchanged.
Using the mark as an input port would require control of the other
cells on its causal path. The open problem is making the moving
source generate a qualifying contact only on a genuine mark.

## Certificate

The cone for the later bit contains eight known western bits and
nine eastern bits. The [proof](../../../Rule30/CanalAncestryEight.lean) checks
all 512 eastern words. For every apparent counterexample the
[certificate](../../../Rule30/CanalAncestryEightTable.lean) excludes a quiet
past of length 32. It uses 1,248 shared records with prefixes of
at most 19 cells. Each record either splits on both possible next
bits or accounts for all four possible preceding pairs. References
can only use earlier records. The kernel checks the
[proposed preimages](../../../Rule30/CanalAncestryWitness.lean) by ordinary
forward evolution and the [inductive argument](../../../Rule30/CanalAncestryChart.lean)
checks the complete set of exclusions.

```sh
lake build Rule30.CanalAncestryEightFace Rule30.CanalAncestryEightSharp
make orbit_fast
python3 -m research canal_ancestry_chart
python3 -m research canal_ancestry_chart --lean | diff - Rule30/CanalAncestryEightTable.lean
python3 -m unittest discover -s tests -p test_canal_ancestry_chart.py
```
