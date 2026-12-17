# An eleven-cell patch grows a recurrent register

Set four fixed ones at sites 0, 3, 4 and 6. Put the two input bits
A and B at sites 9 and 10. Everything from site 11 onwards is blank.
The negative side is the same [periodic background and 272-cell
transition](../recurrent/README.md) for all four inputs.

After 97,331 ticks Rule 30 has generated one of the complete
[21,600-cell register states](../recurrent_range/README.md).
The initial row contains none of that register to the east of site
10. This time the data bit always starts high.

| A | B | Mode | First six data readings |
| --- | --- | --- | --- |
| 0 | 0 | 1 | 1 1 1 1 1 1 |
| 0 | 1 | 0 | 1 0 1 0 1 0 |
| 1 | 0 | 0 | 1 0 1 0 1 0 |
| 1 | 1 | 0 | 1 0 1 0 1 0 |

At visit n read the row at tick 97,331 + 208n. The mode is at
−29,695 − 96n, the data at −23,364 − 96n. The [initial
conditions](../../../Rule30/RecurrentBoot.lean), [four finite
cones](../../../Rule30/RecurrentBootCheck.lean) and [all subsequent
readings](../../../Rule30/RecurrentBootRun.lean) are proved in Lean.
The [register tests](../../../Rule30/RecurrentRangeControl.lean)
therefore apply at every visit.

## What changes behind the register?

Compare visits 0 and 2, aligning the moving registers. All 21,600
cells in the register agree. The first difference on input `10`
is at coordinate 21,644. On `00` it is at 21,668. The next pair
of aligned visits 2 and 4 first differs at 21,735 and 21,776,
respectively. These four positions come from the replay.

[There is a general bound](../../../Rule30/RecurrentDepth.lean).
For any N, take **any N+1 consecutive even visits**, as late as
desired. In one finite strip beyond the register, their states are
pairwise distinct. The width bound depends only on N. For N ≥ 1
the strip starts at coordinate 21,600 and ends before
`2^(832N) + 608N + 1`, a very loose bound.

Here is why. A turn takes 13 ticks and shifts the origin six sites
west. Suppose the entire western part through `2^(26p) + 19p`
repeated after p positive turns. This would be a [translated
return](../../../Rule30/TraceShiftReturn.lean) by 19p in the frame
that moves one site east per tick. The leftmost bit of every
26p+1-cell cone is uniquely determined by its output and the
remaining 26p bits. Enumerating at most `2^(26p)` different windows
forces a spatial period of the western half through site zero.
But the western tail has period 12,238 only before its finite
transition. Its bits at −2 and −12,240 differ. Repeating any putative
period enough times to reach the tail would make them agree.
Applying this contradiction to all gaps p = 32, 64, …, 32N gives
the bound.

This is an unbounded number of **distinct configurations**. A clock
could also produce many distinct states. The proof gives no way to
choose, rewrite and call back an arbitrary word in that strip. In
fact, changing only the strip cannot disturb the already certified
register. A future computation would have to use the information
outside the protected region.

## Causal check and replay

Site 9 at tick one equals A OR B. The eventual mode is NOR(A,B).
Is that first OR the signal controlling the mode? On input `10`,
changing just this cell leaves the first observed mode low and
changes the data from one to zero. Thus the first OR alone fails
this test. The observation about the edited row is a finite replay,
separate from the unedited all-time theorem.

```sh
python3 -m research recurrent_boot 10
python3 -m research recurrent_boot 10 --flip-first
python3 -m unittest tests.python.general.test_recurrent_boot
lake build Rule30.RecurrentBootRun
```

The [replay](recurrent_boot.py) evolves the full light cone using
ordinary Rule 30. The proof only needs the first seven additional
eastern cells per turn because the western half regenerates
autonomously. Neither calculation supplies any register values to
the running automaton.
