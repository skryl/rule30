# Nine ticks at one site for a growing cyclic tag family

Watch **site −4** of Rule 30, on every tick from zero. The first
`000100111` starts one tick before the first spatial alarm of the
[direct population comparison](../../hidden_tile/difference/README.md). The same
nine samples work whether the pulse arrives early or late. An exact
tie keeps the column silent forever.

This gives a one-column test for the [Rise](../../compass_bell/crest_rise/README.md)
family with a literal encoding. A walk is an arbitrary finite word
of up and down steps. Launch the six-phase cyclic tag program on
`100` for each up-step, `010` for each down-step and a final `001000`.
The alarm occurs exactly when a generated or original one reaches the
marked phase. By [Drain](../../general/drain/README.md) it is also equivalent to empty-tape
halting of the compiled cyclic tag machine.

There is no population count or digit expansion at installation.
Each walk step selects just one **16,560-site block**. On a walk of
length n the block for zero-based step i occupies the interval from
90 + 2280n − 16560(i+1) through 89 + 2280n − 16560i. All other
cells of the row are unchanged if that step is reversed.
[doubleReplace](../../../Rule30/HiddenTileDifferencePacket.lean) proves this
for the complete row. Both exterior periods and the sensor are fixed.

## Exact first times

The clock below gives the *start* of the first word. A streaming
receiver knows the answer eight ticks later.

| Up-steps h among n steps | First start |
|---|---:|
| 2h < n | 1223 + 14280n + 2652h |
| 2h = n | never |
| 2h > n | 1273 + 15606n |

For `00`, `01`, `10`, `11` the four starts are 29783, never, never,
32485. The corresponding physical decision ticks are 29791, never,
never, 32493. A positive run can give more than one match.

In the general comparison of a length N word of weight H against a
threshold K, the first starts are 1223 + 7140N + 1326H for H < K
and 1273 + 7140N + 1326K for H > K. The walk installation repeats
each input bit twice and takes K = n.

## Why both branches are reliable

* [Cold](../../../Rule30/CyclicScanChimeCold.lean) excludes the full 17-cell
  past cone at every position in each idle piece and across all joins.
* [Edge](../../../Rule30/CyclicScanChimeEdge.lean) checks all 235 possible seam
  records. [Travel](../../../Rule30/CyclicScanChimeTravel.lean) proves that an
  early pulse gives exactly one start during the final traversal.
  At a tie the pulse is two sites farther west and this start is absent.
* [Reach](../../../Rule30/CyclicScanChimeReach.lean) covers the approach through
  the bend, including windows whose cones cross the edge of a piece.
  [Landing](../../../Rule30/CyclicScanChimeLanding.lean) checks the remaining
  ticks. A tie leaves site −4 high forever from the tenth tick after
  the contact. A late pulse produces the word starting at offset 15.
* [Date](../../../Rule30/CyclicScanChimeDate.lean) joins these intervals.
  [Rise](../../../Rule30/CyclicScanChimeRise.lean) proves the tag equivalence,
  nonregularity as a predicate of the original encoded tapes, and
  separation after arbitrarily many unmarked generations.

The physical clock measures the initial signed population. It
recognizes the outcome without tracing the growing tape itself.
The theorem covers a decidable family and gives no general tag
simulator. The unmarked source can grow indefinitely.

## Replay

```sh
make hidden_tile_pin orbit_fast
lake build Rule30.CyclicScanChimeRise
python3 -m research cyclic_scan_chime 111110
python3 -m research cyclic_scan_chime 1010
python3 -m research cyclic_scan_chime 110 --threshold 1
python3 -m unittest tests.python.cyclic.test_cyclic_scan_chime
```

The replay samples every tick of one exact light cone. The eight
neighboring cells check the earlier spatial result independently of
the column test. The infinite exclusion on ties is a Lean theorem.
