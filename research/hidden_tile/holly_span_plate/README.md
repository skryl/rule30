# One fixed alarm word for Span

For [Span](../holly_span/README.md), either of these two tests detects
exactly whether the cyclic tag system halts.

| Test | Fixed observation | Word length |
| --- | --- | ---: |
| Spatial | Sites −209,787 through −483 on a single row | 209,305 bits |
| Temporal | Site −850 on consecutive ticks | 208,938 bits |

Each test compares against **one contiguous word**. Test every possible
start. Neither test needs the input length, a turn count, the controller
phase or a decoded tape. Both reference words are independent of the
input. They are long because they certify a second observation three
turns later.

## What the words certify

The ordinary table is `1, 01, 11, ε, 01, 0`. The input starts with
three bits abc and continues with any number of freely chosen blocks
d00000. Put P = 69,537. Every hit starts at Pk + 965 on a turn k
when the source is already empty. Once empty, both words start no
later than five further turns after that turn's launch. On the live
branch 011 neither word occurs at any tick.

To construct the words, start with the empty triple and the repeating
six-table controller used after the original tape has passed. Take the
specified interval on tick 965, or the specified duration starting then.
Four controller turns suffice to compute both words exactly.

The first part of either test implies the existing short Holly alarm.
This identifies a turn with a zero triple. The temporal word includes
the missing high three turns later. For the spatial word, its western
end reaches the past light cone of that same missing high. Its eastern
end includes the launching packet. The proof replaces the unrestricted
east by the same completion on both sides, using the packet invariant
to keep the future controller and readings unchanged. A zero triple
three shifts apart is possible only after genuine exhaustion.

## Changing individual pending decisions

Choose any bit value v. On turn k the admission site is 1,184 at tick
Pk + 66,987. A diagnostic intervention replaces that one bit, then
ordinary Rule 30 resumes. The next return is 2,550 ticks later.

| Pending decision to change | Initial admission to set to v | During older block j, beginning at turn K = 3 + 6j |
| --- | --- | --- |
| a | Turn 0 | Set turn K to v XOR d |
| b | Turn 1 | Set turn K + 1 to v |
| c | Turn 2 | Set turn K + 2 to NOT v |

In every case the two other decisions and all remaining controller
instructions survive. At release the short spatial word detects
exhaustion exactly as for the revised triple, on every subsequent tick.
Changing any one decision of the live 011 triple therefore produces
an eventual alarm. These changes test causal dependence. The ordinary
simulation uses no intervention.

## Verification

- [Plate](../../../Rule30/HiddenTileHollySpanPlate.lean) excludes every false
  spatial hit, including during initial processing.
- [Simulation](../../../Rule30/HiddenTileHollySpanSimulation.lean) gives the
  positive-duration simulation and the five-turn delay bound.
- [Column](../../../Rule30/HiddenTileHollySpanColumn.lean) proves the
  corresponding all-start temporal result.
- [Edit](../../../Rule30/HiddenTileHollySpanEdit.lean) checks the six intervention
  choices above, their future packets and the post-release alarm.

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_span_plate 001
python -m research hidden_tile_holly_span_plate 001 --flip 2
SPAN_FULL=1 python -m unittest discover -s tests -p test_hidden_tile_holly_span_plate.py
```

The default replay observes four turns after the initial tape. The
first command finds a temporary short match on tick 965. The long
words reject it. Changing the third admission gives an empty tape at
turn three, and both long words start on tick 209,576. The replay scans
every complete temporal window and checks spatial words at the launch
candidates. The Lean proof covers all times. The three-decision bound
and the possible dependence of the western period on the older stream
still apply.
