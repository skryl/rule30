# Integer comparisons write a fresh Bobbin input

Fix an integer bound N and any finite list of Boolean formulas.
Each input variable names two independently supplied integers and
asks whether the first is at most the second. The resulting binary
word is the intended input for another run of the five Bobbin rules.
A single X/Y input makes the source perform all comparisons, compute
the formulas, write that word in the FIFO and continue on it. The
compiler encodes the integers separately. It never tests their order.

At the first boundary after the target is consumed, the **whole
binary tape and command phase** agree with the intended run after
its first sweep. Every later command agrees as well. In particular,
exhaustion of the compiled word is equivalent to exhaustion of the
target. These are tag-source statements. They do not install the
computation in Rule 30.

## Example

Let p mean x ≤ y. Use the five formulas

    false, NOR(p,p), false, false, p.

With bound 1, x = 0 and y = 1, the computed input is 00001.
It writes 00110 and eventually empties. Reversing the two integers
gives 01000, which writes 00100 and survives forever. The replay
checks these source dates exactly.

| x | y | Input bits | Command at generated FIFO | Residues | Next command | Next tape |
|---|---|---:|---:|---|---:|---|
| 0 | 1 | 2441088497409155271 | 5878954798063019595 | 4 | 5878954798063019670 | 00110 |
| 1 | 0 | 2441088324652355271 | 5878954381944927695 | 1 | 5878954381944927770 | 00100 |

The fixed placement of a gate or a timer in the construction does
not imply common bit lengths or absolute dates. Here the comparison
operands enter clocks of different depths. The number of sweeps is
common to both examples.

## How it composes

[RaceCompile](../../../Rule30/ForwardLoomBobbinRaceCompile.lean) attaches
each integer pair to an input pin of an existing
[Boolean circuit](../../cyclic/scan_bobbin_circuit/README.md). A false pin
contributes no residue, and a true pin contributes its assigned
residue. The source assembles these pins in order in four stages.

* Two sweeps read the fixed X/Y encoding.
* Each [order comparison](../race/README.md) takes
  2N+4 sweeps. Its output is absent or five copies of residue zero.
* The [adapter](../../../Rule30/CyclicScanBobbinCircuitAdapt.lean) uses four
  parallel comparisons on the same operands. Eight additional sweeps
  leave a single 3 for true and nothing for false.
* A three-sweep AND gate with two copies of that signal routes the
  result to the pin's prescribed position. Constant pins use a
  fixed delay for the same duration.

All these stages maintain a neutral write position at every boundary.
At generation 2N+17 the complete FIFO is exactly that of the Boolean
board on the correct assignment. The existing Boolean program can
then run unchanged. For a maximum formula depth d, generation
2N+17+3d+3 yields the desired target FIFO. The
[continuation theorem](../../../Rule30/ForwardLoomBobbinRaceResult.lean)
accounts for absolute command phases, including target lengths
that are not multiples of five.

This is an expensive finite compiler. Widths grow exponentially
with timer depth. Neither a supply of fresh unbounded gate layers
nor undecidability of Bobbin follows.

## Independent replay

The [replay](forward_loom_bobbin_race_compile.py) stores repeated
binary substrings once. A leaf applies its literal appendant if
high and does nothing if low. For a concatenation, the exact lengths
of earlier children give each later child's starting command modulo
five. The resulting binary substrings are joined in order. Reusing
a result for the same substring at the same phase avoids expanding
the enormous initial row. No circuit evaluation is used to advance
the tape. Tests compare the same routine to literal small replays
and check the substitutions against the separate component compilers.

    python -m research forward_loom_bobbin_race_compile 0 1 --bound 1
    python -m research forward_loom_bobbin_race_compile 1 0 --bound 1
    python -m unittest discover -s tests -p test_forward_loom_bobbin_race_compile.py
    lake build Rule30.ForwardLoomBobbinRaceResult
