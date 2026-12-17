# One independent input per generated instruction

For any finite list of two-input functions f and any equally long
bit string v, the [Toggle](../toggle/README.md) loop takes one new bit
per round, without intervention. The same western installation works
with all four initial register states. It uses the functions and v
directly, without evaluating any intermediate register state.

For current operands a,b the physical circuit computes c = f(a,b).
The high bit of a later command is **d = c XOR v**. The pair
returned to the next gate is **NOT c, b XOR d**. For a fixed v the
update is reversible whenever f is permutive in a. The operation
can therefore introduce an independent input and preserve both live
bits in the presence of that input.

## Where the command changes

Take masks differing in exactly one place i. The initial rows differ
in their western preparation. At tick 670 + 748i the **entire rows**
agree except at site −305 − 343i. The command there is opposite.
The [single-cell theorem](../../../Rule30/MarchMaskFit.lean) proves this for
all list lengths, gate tables, initial operands and mask positions.
Both are ordinary evolutions. A [separate diagnostic](../../../Rule30/MarchMaskRound.lean)
can set the command to either bit and has the same return law.

The [new instruction](../../../Rule30/MarchMask.lean) has the same 13-bit arm
as the old one, with left and low temporal words 20421c0 and 1f39c3f
in hex. It toggles precisely mask 124 hex on the 33-bit relay.
[Two ordinary ticks](../../../Rule30/MarchMaskRay.lean) place the difference
in the high command cell and keep the payload intact.

## What persists

For any two different strings with the same gates and inputs, let i
be the first index where their masks differ. This is also the first
unequal **generated** command. The rightmost initial difference is
at −975 − 1091i, by the [column](../../../Rule30/MarchMaskCut.lean) and
[transport](../../../Rule30/MarchMaskCarry.lean) proofs. It travels exactly
one cell east per tick. At any time t the samples at t − 975 − 1091j
therefore distinguish the full strings, with the first unequal
sample at j = i. These are the [same addresses](../tap/README.md) as
for independent command interventions.

The [installation](../../../Rule30/MarchMaskFinite.lean) uses a fixed
period-143 western exterior and a blank east. The active pair starts
at tick 52, origin −26, and moves 343 cells west every 748 ticks.
At each return the newest sample is 194 cells east of the origin.

The [archive theorem](../../../Rule30/MarchMaskResult.lean) establishes
distinguishability. The growing record is still read externally.
Future masks are installed in advance. Supplying them by reading
earlier independent outputs is open.

## Replay

The [replay](march_mask.py) uses a plain Rule 30 run. Starting at
00 with three copy gates and masks 110 gives commands 100, final
pair 11 and archive 010. The [tests](../../../tests/python/march/test_march_mask.py)
compare every three-bit mask to the corresponding diagnostic run
and check the fixed exterior against a scalar replay.

```sh
python3 -m unittest discover -s tests -p 'test_march_mask.py'
```
