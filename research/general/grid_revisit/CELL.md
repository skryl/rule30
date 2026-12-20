# A two-cell register on every return

Physical sites **6 and 7** store a high bit H and a low bit L.
Every visit has the same format, `110000HL1` at sites 0 through 8.
The state can be changed at any visit by replacing just these two
bits. Every subsequent instruction then runs with that replacement
state, even if the previous computation has filled the region east
of the block with other data.

The unmodified machine runs by itself. The replacement is a test of
causality. No change is necessary for execution.

## Check both directions of dependence

Use the fixed table `03120`, floor zero and the alternating input
packets 0, 1, 0, 1, … with one packet per round. A round takes
83,397 ticks. For packet b its two outputs are

    H' = L XOR b
    L' = H XOR (L AND b) XOR H'

In particular, flipping site 6 changes returned site 7, and flipping
site 7 changes returned site 6. [Lean proves](../../../Rule30/GridRevisitQuartExchange.lean)
both statements for **every visit** of the running machine. Under
the unmodified alternating program each pair of rounds subtracts one
modulo four. Starting from 00, the even visits are

| Tick | Sites 6,7 |
| ---: | :---: |
| 0 | 00 |
| 166,794 | 11 |
| 333,588 | 10 |
| 500,382 | 01 |
| 667,176 | 00 |

The two-way dependence is stronger than observing the same return
table across different initial rows. Start at 01, which returns 11
at tick 83,397. At precisely this visit, keep the full evolved row
and compare the following runs.

| Diagnostic change after tick 83,397 | Sites 6,7 at tick 166,794 |
| --- | :---: |
| None | 00 |
| Flip 6 only | 01 |
| Flip 7 only | 10 |
| Flip both | 11 |

A [test](../../../tests/python/general/test_grid_revisit_cell.py)
checks all four on the same initial board with a nonzero periodic
eastern exterior.

~~~sh
make orbit_fast preload_fast
python -m research.general.grid_revisit.grid_revisit_cell 8
python -m research.general.grid_revisit.grid_revisit_cell 2 --initial 1 --flip 1 7
python -m unittest discover -s tests/python/general -p test_grid_revisit_cell.py -v
lake build Rule30.GridRevisitQuartExchange
~~~

## How the block returns

1. [Decode](../../../Rule30/GridRevisitQuartRaw.lean) the two raw
   bits. Three common spin commands followed by 18 control commands
   give a Holly packet at site −126 after 273 ticks. The fixed prefix
   proof permits arbitrary cells beyond the nine-bit block.
2. Run the [population instruction](QUART.md) at that address. It
   computes the usual bucket `min(4, count(w) + 2H + L − k)`. Use
   a [longer return flight](../../../Rule30/GridRevisitQuartCell.lean)
   with 131 extra units of travel, taking 1,310 more ticks. The
   program table emits Holly value 3, 6, 7 or 5 for the four possible
   next states. The leading site is now 5.
3. Nine common cells immediately to the west have value 137 in
   little-endian order. After four ticks they yield the next block
   at site zero with the entire future program restored. The total
   cost is 1,587 more ticks than the corresponding Quart instruction.

The [recurrence](../../../Rule30/GridRevisitQuartRepeat.lean) proves
this for any safe instruction stream. An ultimately periodic stream
admits a common periodic western exterior and a zero eastern exterior.
The [replay](grid_revisit_cell.py) checks the finite prefix of the
trajectory, including decoding and the return field, on the ordinary
Rule 30 orbit. The program still consumes fresh western instructions
and retains four logical states. It gives a reusable two-bit working
register. An unbounded, revisable store and autonomous halt remain
open for this construction.
