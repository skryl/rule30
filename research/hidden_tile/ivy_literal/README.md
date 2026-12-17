# One starting cell decides after a growing queue

The two ordinary inputs of the [unary queue](../ivy_count/README.md)
can differ in a **single Rule 30 cell at site 16857**. Their complete
232-cell raw test windows agree for each of the first 2n+1 turns.
Every one of those tests writes and reads a generated one. Site 0
shows no difference through all of them.

[Peak.literal](../../../Rule30/HiddenTileIvyBit.lean) supplies the two rows
for each n. Write P = 194945. The program contains n copies of 11,
then n+1 copies of ε, then one more 11. Its initial tape is 111
on the full row and 1 on the short row.

* The full row keeps the clock of period P(2n+2) forever.
* The short row first exhausts at turn 2n+1. The [empty word](../ivy_fifo/README.md)
  starts on site 0 exactly at Pq + 24517 for all q ≥ 2n+1.
* The two site-0 columns differ only at Pq + 24483, Pq + 24517
  and Pq + 24616 for those same q. In particular the first
  difference is at P(2n+1) + 24483.

The queue peak grows with n. Its symbols are identical ones.
[Test.source](../../../Rule30/HiddenTileIvyBit.lean) reconstructs the
whole tape from the cyclic phase and the register, exactly as
in the unary construction.

## A lost write merges the later jobs

Choose any one of the n rising turns k, so 0 ≤ k < n. Change the
full row in a separate test, flipping **one** reached bit, either
the writer at site 1640 on tick Pk + 15977 or its generated child
at site 1733 on tick Pk + 16075. Continue ordinary Rule 30.

The lost pair leaves k+2 older items. From the very next turn
the register and every later [232-cell raw input](../../../Rule30/HiddenTileIvyPanel.lean)
agree with the short run. The entire [site-0 history](../../../Rule30/HiddenTileIvyMerge.lean)
agrees with the short run except for exactly two samples, at
Pk + 24483 and Pk + 24517. Its empty reports have the same dates
as on the short input. The two discrepant samples come from
the changed turn itself.

## The two input cells

For every ultimately periodic sequence of [Ivy maps](../ivy/README.md),
[Literal.installation](../../../Rule30/HiddenTileIvyPins.lean) makes the
two input bits independently replaceable at sites **16856 and
16857**. Missing input bits are zero. Every other cell is fixed
for the program. The first eight-cell packet is 60, 62, 61 or
63 for input 00, 01, 10 or 11, with the low bit first. All later
returns use sites 16860 and 16863 as before.

The [packet check](../../../Rule30/HiddenTileIvyLiteral.lean) establishes
that the ordinary first ten commands route these four new headers
to the same four outcomes. [Mounted.equivalent](../../../Rule30/HiddenTileIvyWires.lean)
confirms every site-0 sample, raw input and packet value under
the alternative initialization, including diagnostics on arbitrary
occupied turns. No warm-up delay is needed.
