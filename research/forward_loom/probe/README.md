# Returning a distinction to a fixed site

Two finite words occupy sites 1, 2, …, followed by zeros. When
can a single western half-row bring their difference back to site
0? A complete criterion gives the earliest possible tick. At that
tick the chosen signal is the **second of two consecutive zeros**
at site 0. The other candidate never gives this signal. Both
executions use the same western half and ordinary Rule 30 alone.

For example, take a zero spacer of length n. Put an unknown bit at
site n+1. The [address construction](../../../Rule30/ForwardLoomProbeBit.lean)
depends only on n, and permits **any** continuation east of that
bit. A one gives the first double low at ticks n and n+1. A zero
keeps the detector quiet forever. Even and odd lengths both work.

## Criterion and timing

Pack bits low first, with site 1 at bit zero. For a word x, iterate
the right-moving Rule 30 frame and observe a symbol at each step.

```
H(x)      = x XOR ((x >> 1) OR (x >> 2))
symbol(x) = (x AND 1, (x AND 3) != 0)
```

These are the first cell and the OR of the first two cells of the
remaining eastern region. They specify exactly the information
which can cross the right-moving boundary into the rest of the row.

* If the symbols never differ, every common western setup gives
  identical cells at all sites i ≤ t at tick t. For instance 2
  and 6 have this property.
* Otherwise let r be the first different symbol index, starting at
  zero. Put e=1 if the first components still agree, e=0 otherwise.
  Set T=2r+e. Every common western setup gives the same site-0
  trace through T. A finite construction achieves distinct values
  at T+1.

The extra tick lets an OR difference reach the next cell. At
time r+e there is a discrepancy at site r+1 and agreement on all
sites to its west. To pass it west at full speed, we need zeros
along a diagonal. In the reference run site r−j is zero at tick
r+e+j for each j from 0 through r. Rule 30 passes a difference from
the right whenever the middle cell is zero and the left cells
agree. At T the two origins are low and their eastern neighbors
differ. At T+1 the reference is high and the other origin is low.

The installer forces those diagonal zeros by choosing the
reference trace at site 0. Every other input in the comparison is
high, with a leading high when e=1. After T, site 0 on the reference
stays high. Thus no earlier pair of lows can occur. Inverting the
specified trace once produces a western half-row alternating
outside sites 0 through −(4(T+1)−1). All western bits, including the
finite part, are common to both candidates. The result survives
arbitrary changes strictly east of site T+1 in either candidate.

## Scope and checks

The construction uses the candidate pair in advance, including
its first distinguishing depth. It does not use which of the two
is actually present. The alarm itself uses one stationary site,
without a supplied observation date. For every k, the
[stored-word theorem](../../../Rule30/ForwardLoomProbeStore.lean) supplies
pairs of Vault outputs agreeing on their first k cells that admit
such a comparison. This theorem starts from the stored words as
candidate rows. It leaves open a continuous queue in which writes
repeatedly feed new reads and updates.

Import [ForwardLoomProbeStore](../../../Rule30/ForwardLoomProbeStore.lean)
for the Lean results in `Rule30.ForwardLoom.Probe`. Main declarations
include `physical_iff`, `optimal`, `Split.signal`, `Split.robust`,
`fixed`, `encoded`, `isolated` and `saved`.

```sh
python -m research forward_loom_probe 0 0x10000
python -m research forward_loom_probe 0 0x20000
python -m research forward_loom_probe 2 6
python -m unittest discover -s tests -p test_forward_loom_probe.py
```

The replays report the gap start and first difference, respectively
16 and 17 for the first example, 17 and 18 for the second. The
third detects a common cycle. A search limit reached without a
cycle or distinction raises an error. The tests compare all 1024
pairs of five-bit words and check address examples through n=256.
The infinite-time statements are proved in Lean.
