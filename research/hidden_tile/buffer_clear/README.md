# A single generated cell controls arbitrarily many later commands

The [ripple carry](../buffer/README.md) has a causal test at any
non-resetting command. In an ordinary run take the cell holding that
command's candidate carry. On a separate run, clear just this cell
after observing the same tick. Resume ordinary Rule 30 on the
changed row. The later packets and their controls remain intact.

[Buffer.State.pivotal](../../../Rule30/HiddenTileBufferEffect.lean) proves
when this removes a full report. It does so exactly when the
chosen cell is 1 and every later command is Propagate. A later
Generate restores a 1 in both runs. A later Kill clears both.
The theorem concerns the full 193-site detector at every tick,
including the whole infinite future.

[Buffer.decisive](../../../Rule30/HiddenTileBufferEffect.lean) gives examples
with arbitrarily many Propagates before and after the chosen
Propagate. The addends are a string of ones and a 1 padded with
leading zeros. The carry is generated at the least significant
place. The original orbit reports. Clearing one reached carry
later in the chain prevents all reports.

## Physical coordinates

Number the L commands from zero. For command i define

~~~text
n = 913L + 5
j = 10n − 9 + 141(L − i)
t = 830i + 782
z = j − 119
~~~

[Buffer.State.exposed](../../../Rule30/HiddenTileBufferClear.lean) proves
that the bit at site z and tick t is the OR of the incoming bit
and this command's data. Site z − 17 at tick t + 48 holds the
actual outgoing bit, including the effect of the clear control.

The [additional certificate](../../../Rule30/HiddenTileBufferFlip.lean)
follows the changed orbit whenever the first bit was 1. Both
possible late arrivals return the standard early signal. Their
western preparation pairs stay identical to those in the original
run. [Buffer.Ready.advanceClear](../../../Rule30/HiddenTileBufferClear.lean)
therefore recovers the complete remaining western row. No external
forcing is involved in either subsequent evolution.

## Raw alternating gates

A second encoder uses one raw data bit A and one raw enable bit B
per place. The update from an incoming bit E is

~~~text
(E OR A) AND B
~~~

[Buffer.computes](../../../Rule30/HiddenTileBufferRaw.lean) proves the
detector evaluates an arbitrary sequence of these operations
starting at zero. [Buffer.gate](../../../Rule30/HiddenTileBufferRaw.lean)
locates both gates in the reached cells. The enable bit is simply
the complement of the clear control.

[Buffer.independent and enableOnly](../../../Rule30/HiddenTileBufferPacket.lean)
prove disjoint support at the first command. Changing A replaces
a literal 828-bit packet and nothing else. Changing B leaves that
whole packet and the adjacent 78-bit piece untouched. Analogous
separation holds in the recovered suffix at each subsequent
command. The initial encodings of later commands go through the
inverses for earlier stages.

## Replay

~~~sh
python3 -m research hidden_tile_buffer_clear GPP 1
python3 -m research hidden_tile_buffer_clear GPG 1
python3 -m research hidden_tile_buffer_clear --raw 110101 1
python3 -m unittest discover -s tests -p test_hidden_tile_buffer_clear.py
~~~

In both three-command cases the intervention clears site 27594
at tick 1612. The original runs report at 189093. With GPP the
remaining carry goes to zero and the detector stays silent. With
GPG the last command generates a new carry and the report returns
on schedule. The raw input 110101 encodes GPP.
