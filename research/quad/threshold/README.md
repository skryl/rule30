# A signed sum sets the first alarm time at one fixed site

Watch absolute site **−54 at every tick**, beginning at tick zero.
Report on the first occurrence of the following 13 values, in order.

```text
0010111100010
```

The input is any list of [Tally](../tally/README.md) operations. Start
the sum at zero. Each `inc` adds one, `dec` subtracts one, `tAB`
leaves it unchanged and `sAB` adds the NOR of A and B. Both negative
intermediate sums and negative final sums are allowed.

* For a positive final sum the site **never** gives the pattern.
* For a final sum $S\le 0$ the first occurrence starts at
  $3864L-92+116104S$, where $L=629n+17$ for $n$ input operations.
  It completes twelve ticks later.

No part of the readout needs the formula. One fixed shift register
suffices. The formula describes how a physical arrival time encodes
the magnitude of the sum on the reporting branch. Each extra unit
below zero advances the first report by 116,104 ticks. Even at one
fixed input length the number of possible first times grows with
the length. [Lamp](../lamp/README.md) had a single first report time for
each fixed program shape.

## Three equal-length runs

| Input | Sum | First start | First complete |
| --- | ---: | ---: | ---: |
| `dec` | −1 | 2,379,948 | 2,379,960 |
| `t00` | 0 | 2,496,052 | 2,496,064 |
| `inc` | +1 | Never | Never |

The AVX-512 replay observed this column at every tick through
2,496,178 in each run. Infinite silence in the last case is
[a theorem](../../../Rule30/Quad/GliderThresholdRace.lean).

## How the signal finds the detector

Each input operation supplies 592 copies of its ordinary Tally
instruction. Then come two decrements and $37n+15$ copies of
`t10`. These final instructions each have two identical idle
cards. The same operation always encodes to the same 2,988,416
cells. Everything outside the $n$ fields is common at that length.

Put $T=3864L$. The 38-cell initial marker starts at site
$J=14+1184L$. Below it, each instruction occupies 5,048 rays.
Ray $j$ visits ordinary site $j+t$ at tick $t$. At the beginning
of instruction $i$ the marker is on ray $J-5048i$, and its tick is

$$
3864i+46C_i,
$$

where $C_i$ is the signed sum in the expanded program so far.
The marker therefore starts at physical site
$14+1184(L-i)+46C_i$.

Write $S=-d$ on the reporting branch, $0\le d\le n$. During the
idle trailer, $C_i=-2-592d$. Exactly $23d$ instructions before the
end the marker starts at site −78, since $1184\cdot23=46\cdot592$.
The idle trailer is long enough to include at least six complete
instructions before this crossing. The 38 marker bits alone force
the next 13 readings of site −54, beginning at that tick. All of
these cells are on the program side of the receiver boundary.

## Why the first occurrence is exact

Waiting cards have 46 phases. The kernel rules out the pattern at
every offset of all six types, including across neighboring cards.
While the observer sees waiting material, no occurrence is possible.

On a reporting input, the last six idle instructions cover the
remaining approach. Only the final four cards need their active
cones checked. The proof follows the known prefixes of those cards
and rules out every earlier possible start of the pattern, including
overlapping starts in the last three ticks before the crossing.

On the silent branch the expanded sum is at least 590. The head is
delayed. Its boundary at ray $14-T$ follows the waiting clock for
at least $T$ ticks. Below that boundary a common initial receiver
is prepared by leftward inversion. At tick $T$ all sites below
14 have the [latched](../../../Rule30/Latched.lean) zero configuration.
The column at −54 then repeats with period 17. The last 80 ticks
before this transition are determined by the final 68 lower cells
and the earlier 160 upper cells. A finite check excludes the pattern
through the transition and on the periodic continuation.

This preparation depends only on $L$. The upper exterior is blank.
The lower exterior has period 816 in a fixed absolute phase below
$-296-144T$. The factor of 17 in $L$ ensures a common phase even
as the length varies.

## What can be decided from the raw input

A finite automaton predicting the alarm by reading the initial patch
from right to left needs at least $2m+1$ states on words of length
$2m$ alone. This includes an automaton chosen separately for each
length. The [proof](../../../Rule30/Quad/GliderThresholdLayout.lean) first
splits the physical bits into independent fields for the two halves,
including the marker and the precomputed receiver.

In $m$ operations the first half can have any sum from $-m$ to $m$.
For two sums $a<b$ append the same second half of sum $-a$.
Only the first input reports. Thus all $2m+1$ first halves require
different states. This proves nonregularity directly on the encoded
bits. There is no promise restricting the sign of the sum.

## Reproduction and scope

```sh
make orbit_fast preload_fast
python3 -m research quad_threshold dec
python3 -m research quad_threshold t00
python3 -m research quad_threshold inc
python3 -m unittest discover -s tests -p test_quad_threshold.py
lake build Rule30.Quad.GliderThresholdWord
```

The [replay](quad_threshold.py) prepares only the exact initial light
cone of the displayed column through the requested final tick.
The proof covers the full ordinary orbit. Neither involves edits.

The detector has no timing input. The encoded computation still has
a finite bound $T$ on the first report for each length. The result
does not establish general access to growing memory, indefinite
program execution or Turing universality.

## Lean results

The namespace is `Rule30.Quad.Glider.Threshold`.

| Modules | Results |
| --- | --- |
| [Pattern](../../../Rule30/Quad/GliderThresholdPattern.lean) | `active`, `waiting` |
| [Seam](../../../Rule30/Quad/GliderThresholdSeam.lean), [Input](../../../Rule30/Quad/GliderThresholdInput.lean), [Race](../../../Rule30/Quad/GliderThresholdRace.lean) | `reconstruct`, `silent`, `closure`, `delayed`, `crosses` |
| [Cone](../../../Rule30/Quad/GliderThresholdCone.lean), [Cuts](../../../Rule30/Quad/GliderThresholdCuts.lean), [Final](../../../Rule30/Quad/GliderThresholdFinal.lean), [Approach](../../../Rule30/Quad/GliderThresholdApproach.lean), [First](../../../Rule30/Quad/GliderThresholdFirst.lean) | `cone`, `finalCard`, `through`, `aligned` |
| [Program](../../../Rule30/Quad/GliderThresholdProgram.lean) | `hits`, `misses`, `verdict`, `phases` |
| [Layout](../../../Rule30/Quad/GliderThresholdLayout.lean), [Word](../../../Rule30/Quad/GliderThresholdWord.lean) | `cell`, `outside`, `split`, `slots`, `shift`, `states`, `nonregular` |
