# The first broken clock reports an illegal debit

The [meter](TWENTY_THREE_METER.md) runs an unbounded counter coupled
to a binary adder. Its instructions accumulate, subtract or ignore
each sum bit. A debit when the counter is zero and the sum bit is one
is illegal. A stationary column cannot follow this particular readout.
The detector below moves west, looking every tick, including between
instructions. It never reads or reconstructs the counter.

## What to watch

At tick T set z = floor((−638 − 13T) / 27).

1. For each T ≥ 12 compare the cell at (T, z) to (T − 12, z − 12).
   These cells lie on the same right-moving diagonal. They always agree
   on a legal run. The first disagreement signals underflow.
2. For an alternative with a single fixed word, follow the same diagonal
   from (T − 12, z − 12) to (T, z) in steps of (+1, +1). Look for
   **0110101010101** ending on 27z + 13T = −638. On a legal run this
   word is excluded everywhere on and west of the line, at all times.

The first failed debit at instruction j (zero based) produces the word
at T = 540j + 547 and z = −287 − 260j. The first broken repetition is
27 ticks earlier if the incoming carry plus the two operand bits totals
one. It coincides with the word if the total is three. The presence theorem only needs one
occurrence. The exact first-date theorem is for the broken repetition.

```sh
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_fence -- 111 000 +--
# avx512 through 1627
# First clock break ends at tick 1600 site -794
# 0110101010101 ends at tick 1627 site -807
```

The [replay](bobbin_relay_rail_twenty_three_fence.py) takes a row and
a time budget and samples 19 sites per tick. This covers the westward
motion of up to six sites over the twelve ticks plus the diagonal
itself. A silent finite replay only certifies the observed prefix.

## Why it works

Ahead of the head, the two kinds of raw stock, 14 and 20 cells wide,
follow a 12-tick cycle on each right-moving ray. A legal computation
can leave this cycle only behind the monitored line. The proof tracks
the delay in front of the head through every piece of each instruction.
One extra pulse delays the head by 12 ticks, giving a debit room to
advance it later. A failed debit advances it too early. The next raw
cells then expose the same diagonal word for both possible carries.

* [Finite stock checks](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldFenceTile.lean)
  and [composition](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldFenceGuard.lean)
  control the region in front of the head.
* [First report](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldFenceWhen.lean)
  gives the exact date and both directions of detection.
* [The word theorem](../../../Rule30/BobbinRelayRailTwentyThreeParallelFieldFenceWord.lean)
  proves the all-time exclusion and the forced occurrence on failure.

These are properties of the actual Rule 30 orbit for arbitrary operand
and instruction streams. The report is local but moves. An intrinsic
halt signal for a universal source is still missing.
