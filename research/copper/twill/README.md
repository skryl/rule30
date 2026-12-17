# Every Track controller sweep has a Rule 30 implementation

For any finite [Track controller](../../../Rule30/DoubleRelayBobbinTrackTypes.lean)
and any legal nonempty input word, one ordinary Rule 30 orbit displays
**the entire output word of one controller step**. The controller can
update a carry from letter to letter, or propagate a unique flag back
across the entire word. The [initial masks](../../../Rule30/CopperTwillMasks.lean)
for different letters are disjoint. The command positions depend only
on the width, alphabet and controller. No state calculation is needed
to prepare the row.

This covers each reachable sweep of the [two-counter controller](../../../Rule30/DoubleRelayBobbinWeaveCounterSmallRun.lean).
**The output is a sequence of raw cells. Recirculating it as the next
input on the same orbit remains open.** The theorem
[Twill.external](../../../Rule30/CopperTwillResult.lean) makes this cost explicit.
It matches two-counter exhaustion when an external process reads out
and reinstalls each successive word. That process is outside Rule 30.

## A nondestructive one-cell read

Use the [Switch register](../../forward_loom/switch/README.md) with the first two
states representing a high and a low carry. Write s for a swap and c
for a cycle. Every row below permutes the register. Five ticks into
its fourth operation, sample offset zero of the packet at the start of
that operation.

| Desired value for high, low | Operations | Register permutation |
| --- | --- | --- |
| 11 | ssss | ABC |
| 00 | sssc | CBA |
| 10 | sscs | ACB |
| 01 | sscc | CAB |

[Light](../../../Rule30/CopperTwillLight.lean) checks the eleven-site cone for
all allowed packet profiles. The middle choice of swap or cycle selects
whether carry enters the test. The last operation chooses polarity.
[Read](../../../Rule30/CopperTwillRead.lean) proves the sampled bit and exact
restoration by the inverse permutation. This permits any number of
different queries of the same carried decision.

## A complete sweep

An initial command sets the carry low. One command per input symbol
then toggles it for every marked broadcast letter. The legality condition
permits at most one such letter. In a second pass each prefix-mode
letter first toggles the carry if marked. The controller now uses that
carry in every lane of this letter's output. Local and halt sweeps have
zero carry.

For an alphabet of A symbols and maximum per-letter output M, each
letter reserves M groups of A lanes. Each lane takes one read and its
inverse. Exactly one lane is high per written symbol. An empty group
has no high lane. [Decode](../../../Rule30/CopperTwillDecode.lean) proves that
concatenating the occupied groups in order gives the entire controller
output, including empty, variable-length and multi-symbol writes.

With n input symbols there are L = 1+n+n(1+2AM) commands. Use
N(0)=0 and N(k+1)=23N(k)+4. At zero-based command k the raw sample
lies at

```
p      = 23 N(k) + 3
tick   = 78 p + 5
site   = 8 + 2717 N(L) − 39 p
```

At the end the [site-2 detector](../../../Rule30/CopperTwillAlarm.lean) reports
exactly a high broadcast. This is a control bit. It does not recognize
general two-counter exhaustion. On a diagnostic copy only, flipping
one cell at the end of the first pass toggles every subsequent carry.
[Edited](../../../Rule30/CopperTwillEdited.lean) and
[Stream](../../../Rule30/CopperTwillStream.lean) show the effect on *all* output
lanes with the original future commands untouched.

## Finite replay

```sh
python3 -m research copper_twill 010 broadcast
python3 -m unittest discover -s tests -p 'test_copper_twill.py'
lake build Rule30.CopperTwillResult
```

The tests cover all four display functions at full spacing, including
both high-carry packet profiles. The small scan examples use shortened
idle intervals for numerical replay. The disjoint masks and all-time
detector theorem concern the full spaced construction. Its physical
intervals grow exponentially with command count.
