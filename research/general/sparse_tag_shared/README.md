# Reading the alarm's own inputs

[Shared.construction](../../../Rule30/SparseTagShared.lean) meets the full
[pass interface](../../../Rule30/Plan/Pass.lean) for the [14-phase sparse
table](../sparse_tag/README.md) on every finite binary input. The patch and
latest possible positive alarm time both have linear upper bounds
in the input length. The constants are large. The source language
is decidable and nonregular.

**The physical test** compares the same [171 cells](../../hidden_tile/curtain/README.md)
at sites −170 through 0 on every tick. Their match is equivalent
to eventually reading a one at phase 3. It never consumes any
output from the reader.

**The passive reader** infers how long the row has evolved and
recovers the input from the first comparison's actual packets.
It then computes the complete source frame externally. Its
window and running time are unbounded. Its first operands and
the later comparisons were prepared at installation. Nothing in
this proof generates the next test from a preceding result.

## Replays

~~~sh
lake build Rule30.SparseTagShared
make hidden_tile_pin orbit_fast
python3 -m research sparse_tag_shared 01 --depth 1
python3 -m research sparse_tag_shared 01000000001000 --depth 2
python3 -m unittest discover -s tests -p test_sparse_tag_shared.py
~~~

| Input | Passes completed | Sample tick | Tape recovered | First match |
| --- | ---: | ---: | --- | ---: |
| `0001` | 0 | 0 | `0001` | 186,422 |
| `01` | 1 | 12 | `0100000` | 275,800 |
| `0000` | 2 | 24 | Empty | Never |
| `00000000001000` | 1 | 12 | `0001000` | 398,693 |
| `01000000001000` | 2 | 24 | `01000000001000` | Never |


The [runner](sparse_tag_shared.py) samples one row every tick
through the full chain duration plus 68 ticks. It checks a live
frame on that same row. The statements about permanent silence
follow from [Lean](../../../Rule30/SparseTagShield.lean).

## One comparison with two uses

Let n be the input length. Write the complement of each bit in
the first n packets. Follow them by the n input bits in order,
forcing positions 3, 17, 31, … to zero. Add low packets for
padding. Each pair contributes one high packet unless its
input was a one at phase 3. In that case it contributes zero.
A [strict comparison against n](../../../Rule30/SparseTagJob.lean) therefore
detects precisely a mark during the initial pass.

If the comparison passes without a mark, the [next comparisons](../../hidden_tile/curtain/README.md)
load automatically from the lower part of the same row. These
compare both orientations of each remaining signed field. The
installer extracts the fields and prepares the continuation
by inversion. No pairwise expansion or population count is
needed during installation.

Packet i has its low site at D − 8280(i+1), where D is the
western end of the guard padding. [Offset 153](../../../Rule30/SparseTagOperand.lean)
of the packet contains the complement of the original bit.
The entire edge east of the alarm board is a function of n
alone, as is D. This removes the separate input copy of the
[previous construction](../sparse_tag_frames/README.md).

## What a finite observer can tell

Round ⌈n/4⌉ up to K in the sequence 8, 2048, 524288, …
and pad the first comparison to max(2n,2K) packets. K is
at most 64n+200. [The finite patch](../../../Rule30/SparseTagMountLinear.lean)
uses at most 2254000K+23 cells. The left exterior is alternating
and the right exterior is blank.


Use 12 times the [previous checkpoint schedule](../sparse_tag_frames/README.md).
Every [live checkpoint](../../../Rule30/SparseTagSchedule.lean) is at most
6144K ticks old or at least 783360K ticks old. The logarithmic
bound on positive source passes puts every reporting frame
in the early range. The detector can first fire only after
the early range and before 560000K ticks.

For a visible radius r of at least 100000, look for 128 zeros
at q = ⌊r/100000⌋ − 1. Early on, the intact packet track guarantees
that a blank run there implies q ≥ K. Late on, the terminal stripe
has been spreading from site −6 since the last comparison. It
bounds both the age and K from the same observation. In either
case the visible radius covers the rightmost one and all the
rays needed to reconstruct the first n packets.

The [edge inverse](../../../Rule30/SparseTagExtract.lean) first reads n
in unary from the rightmost one, using its position to reverse
the known transform. Subtract the edge's initial position from
its observed position to get the elapsed time t. Reverse just t
ticks down to the required packets. Read their bits at offset
153, undo the complement, recover the checkpoint depth and
evaluate the frame. No such calculation is needed at the alarm.
