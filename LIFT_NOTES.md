# Spatial periods and the weight of a temporal cycle

These results leave eventual alternation of the single-seed center open.

## The number of low samples

Let a column repeat with period `p` after an arbitrary transient. Assume the initial row has a leftmost black cell. Theorem `Rule30.Center.low_weight` proves that if `p ≥ 8 · 3^k`, each periodic block of length `p` contains at least `k+1` zeros. The single-seed specialization is `center_low_weight`.

To see this, take a late tick `t` where the column immediately to the left fails to repeat. Such ticks exist arbitrarily late by the moving left edge. The observed bit at `t` must be zero. For every positive `n` that fits in the periodic tail there must also be a zero between `4n` and `11n+1` ticks before `t`. Otherwise the `7n+2` consecutive ones in that interval would force the right neighbor to agree at `t` and `t+p`, contradicting the failure. Taking `n = 2 · 3^j` gives disjoint intervals. The first `k` of them and `t` itself fit in the last `8 · 3^k` ticks.

## Pulling a spatial period backward

Write `F` for a full Rule 30 update on the infinite line. Theorems in `Rule30.Center.Lift` apply to arbitrary rows.

| Theorem | Conclusion |
| --- | --- |
| `global_two` | If `F²(x)` has spatial period `p` divisible by three, then `x` has spatial period `2p`. |
| `global_even` | If `F^(2n)(x)` has spatial period `p`, then `x` has spatial period `3 · 2^n · p`. |
| `two`, `even` | The corresponding implications hold on finite intervals, with explicit right margins. |
| `blank` | A blank interval after `t` ticks forces the period `P = 3 · 2^⌈t/2⌉` on an earlier interval with right margin `12P + 3`. |

The first bound is sharp. Repeating `000101` gives the successive rows obtained by repeating `101101` and `001001`. Their periods go from six to three. The divisibility condition matters since repeating `001` becomes all ones and then all zeros.

A scan from right to left recovers one earlier row by remembering a pair of bits and reading one output bit. Only the leading bit of the pair and its OR matter, giving three states. Two successive scans use nine states. Compare the three scanner states at positions `j, j+p, j+2p` on a periodic interval. Advancing all three scanners by the same three input bits cannot increase a rank in the range 0 through 10. Shifting by a whole period changes a triple of the form `(a,b,c)` to one of the form `(d,a,b)`. The ranks of overlapping triples cannot be equal and positive. Consequently some two of the three states must agree within the allotted margin. One further period of matching input then forces agreement at distance `2p`.

Lean checks the rank comparisons with `decide +kernel`. The optional script `scripts/center_lift_ranks.py` regenerates the packed table using the strongly connected components of the graph on ordered triples.

## Combining the two- and three-step inverses

A blank interval has spatial period one. Reversing six ticks with
`Lift.even 3` yields period 24. This is precisely the divisibility needed
by [the three-step result](Rule30/CenterLift3.lean). Every earlier group
of three ticks then costs just one further doubling. For `t ≥ 6`, let

```text
n = ⌈(t−6)/3⌉,  P = 24 · 2^n.
```

[The finite-interval proof](Rule30/PrizeLift.lean) pads the blank
forward by at most two ticks. Blankness on the inclusive interval
`[a+t, b+t+42P+5]` at tick t implies equality between sites j and j+P
on the initial row for every j in `[a,b]`. Successive margins form a
geometric sum. This step needs the local lifting theorem because the
rest of the row can be arbitrary.

## Four reverse steps per doubling

[PrizeLiftFour](Rule30/PrizeLiftFour.lean) proves that if 24 divides p
and the row after four ticks agrees at j and j+p for every j in
`[a+4, b+74p+4]`, then the initial row agrees at j and j+2p for every
j in `[a,b]`. In particular the implication holds on the whole line.

Compare the three inverse scans already covered by the three-tick
theorem, followed by a fourth scan at offsets 0 and 2p. A second copy
compares offsets p and 3p. As long as a disagreement survives, the
first rank table confines each scanner to 40 states when its rank
stays constant. On this smaller set a joint rank and phase separate
each pair of states from its rotation by one period. The phase returns
after p steps because its cycles have lengths dividing eight. The
resulting contradiction is checked in `agree`. The kernel verifies the
local inequalities at all 243 single states and all 1,600 live pairs.
Run `python3 scripts/prize_lift_four.py --check` to regenerate the tables.

There is an obstruction to replacing four by five. Repeat the word
`0xe094ccf9f100172222040a7f` with bit zero at the origin, reading from
the least significant bit. The initial sites 0 and 48 differ. After
five ticks the entire row has period 24.
[PrizeLiftLimit](Rule30/PrizeLiftLimit.lean) checks this on all 96 residues
and transfers it to the infinite line.

## Blank intervals have a smaller preimage tree

For a blank output block, [PrizeBlank](Rule30/PrizeBlank.lean) tracks only
preimages that actually occur in the inverse tree. Each branch uses one
of four possible two-bit starting states. Two passes settle the state and
a third copy accommodates rotation of the word. The kernel checks that
period 12 suffices through 17 reverse ticks and period 24 through 65.
[PrizePullback](Rule30/PrizePullback.lean) handles longer times by
removing groups of four until 62 to 65 ticks remain.

| Time t | Period P | Extra margin E |
| --- | --- | --- |
| 0 to 17 | 12 | 36t |
| 18 to 65 | 24 | 72t |
| 66 or more | 24 · 2^⌊(t−62)/4⌋ | 4680 + 73P |

Blankness on `[a+t, b+t+E+P]` at tick t gives equality of sites j
and j+P on the initial row for every j in `[a,b]`. The right margin
accounts for unknown exterior data at every inverse step.

## A shorter contradiction at a moving edge

When a marker occurs at both b and b+p, the corresponding bits at
offsets −1 and 0 in the preceding row are forced to zero. This
recovers the spatial equality farther left. At each inverse step the
recovered interval grows one site left while the leading one retreats
one site right. After `⌈p/2⌉` steps they cover a full period between them.
The leading one would then equal a blank site. If that site lies beyond
the monitored boundary, `Plan.ShortAlarm.blank` certifies it from the
history of the adjacent zeros. For `p ≥ 8`, one extra period covers
the marker margin per step, so [edgeWidth](Rule30/CenterEdge.lean)
is now `p·⌈p/2⌉+7`, down from `9p²+7`.

## Application to isolated bursts

A candidate repeating block `0^h w`, where w has length m > 0 and
begins with one, is impossible for `h ≥ Burst.separation m`. The
[burst theorem](Rule30/CenterBurst.lean) combines both improvements
with [faster propagation under a held one](Rule30/PrizePin.lean).
The sufficient gap grows on the order of `2^(11m/5)`. The earlier
two-tick argument gave `2^(4.5m)`.

| Burst width m | Earlier sufficient gap | New sufficient gap |
| ---: | ---: | ---: |
| 1 | 84,145 | 490 |
| 2 | 21,252,171 | 1,680 |
| 3 | 84,971,607 | 1,764 |
| 4 | 21,743,861,873 | 2,365 |

These uniform bounds can be much larger than the best checks for
particular words. The [distinct-start argument](HIGH_NOTES.md)
uses this same function to control periods of bounded weight.
