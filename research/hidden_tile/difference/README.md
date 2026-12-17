# A direct two-sided population test

A fixed detector watches sites −11 through −3 for `010101101`
at every ordinary Rule 30 tick. Given a word of n bits containing
h ones and a threshold k ≥ 0, it fires exactly when **h ≠ k**.
A tie suppresses the report and locks the detector in a silent state.

[Difference.correct and Difference.reading](../../../Rule30/HiddenTileDifferenceCode.lean)
prove the following table for all words and thresholds. Put
T = 1258 + 7140n + 1326k.

| Condition | First hit | What happens |
| --- | --- | --- |
| h < k | 1224 + 7140n + 1326h | The moving pulse reaches the detector early. |
| h = k | none | The pulse arrives at the contact on time and extends a stationary stripe. |
| h > k | T + 16 | The ordinary clock reaches the contact before the pulse. |

The detector receives no timing information. Later hits on positive
inputs can occur. Negative inputs stay silent forever.

## Unequal populations

Writing every input bit twice and taking k equal to the original
length tests whether the original counts of zeros and ones differ.
For an original word with n bits and h ones, the doubled tape has 2n
bits and 2h ones. The [same theorem file](../../../Rule30/HiddenTileDifferenceCode.lean)
proves the first hits are

* 1224 + 14280n + 2652h if there are fewer ones than zeros
* 1274 + 15606n if there are more ones than zeros.

There is no hit on equal counts, including the empty input.
For example, at length two the first reports on `00` and `11`
are 29784 and 32486. Both `01` and `10` stay silent.

The encoder uses a fixed template depending only on the original
length. Each bit selects one of two fixed 16,560-site blocks.
[Difference.doublePacket and Difference.doubleReplace](../../../Rule30/HiddenTileDifferencePacket.lean)
prove literal replacement on one interval per bit. Counting from zero,
slot q starts at 90 + 2280n − 16560(q+1) and ends just before
90 + 2280n − 16560q. No count, pairwise XOR or source execution
is computed during installation. Both physical space and the last
possible first hit are linear in n. The direct inverse used for the
timing stripe takes quadratic work in n.

## One pulse, three outcomes

In this section n and h refer to the actual threshold input, after
duplication if used. The [installation](../../../Rule30/HiddenTileDifferenceInstall.lean)
extends from −4T−22 through 90 + 1140n + 233 and has tails `01`
and `00101111110010100101001110`, both indexed outward.
The proof uses moving rays j = x−t. Physical sites remain fixed for
the detector and the replay.

The [same data blocks](../balance/README.md) advance the pulse
in the moving frame. Its delay per bit is 7140 ticks for zero or
7310 for one. Every block has width 8280. The path then has 17k plain
segments followed by seven short, two long and ten plain segments,
all in traversal order. Those last nineteen segments have total
width 1362, total delay 1190 and zero phase offset modulo 17.

The [layout proof](../../../Rule30/HiddenTileDifference.lean) puts the last
ray at J = −14−T. The pulse arrives at that ray at tick
T + 170(h−k). At an earlier ordinary crossing the marked prefix
appears at sites −11 through −3 if h < k. The [idle gap](../../../Rule30/HiddenTileDifferenceGap.lean)
and [approach](../../../Rule30/HiddenTileDifferenceEarly.lean) proofs exclude
premature hits. As long as h ≥ k, the [upper pair](../../../Rule30/HiddenTileDifferenceClock.lean)
follows the ordinary period-17 clock up to T.

At T the [lower contact](../../../Rule30/HiddenTileDifferenceRewind.lean)
is fixed. Its first eight bits, outward from J−1, are `01000001`.
The stripe farther west is alternating and already stationary through
site −22. The two cases now diverge.

* A tie puts the pulse at J. The [contact proof](../../../Rule30/HiddenTileDifferenceContact.lean)
  considers all 235 possible incoming prefixes, branching on each
  extra bit needed to reach 21 sites. None reports in the next ten
  ticks. At T+10 every possibility extends the alternating stripe
  through site −4. In particular site −5 remains zero forever while
  the marker requires a one.
* A higher count leaves an idle segment beginning at J. The same
  lower contact now produces `010101101` at T+16, with no earlier
  hit.

[Difference.silent](../../../Rule30/HiddenTileDifferencePin.lean) handles
all later ticks on ties. All of these claims concern autonomous
orbits from the initial row. The lower contact is initialized by
backward calculation against an idle clock and never driven during
the run.

The construction provides a population test with a length-dependent
deadline. By itself it gives no simulation of an unbounded queue.

## Replay

~~~sh
make orbit_fast hidden_tile_pin
python3 -m research hidden_tile_difference 00 --threshold 1
python3 -m research hidden_tile_difference 01 --threshold 1
python3 -m research hidden_tile_difference 11 --threshold 1
python3 -m research hidden_tile_difference 0101
python3 -m unittest discover -s tests -p 'test_hidden_tile_difference.py'
~~~

The [replay](hidden_tile_difference.py) checks every tick through
T+84 by default, verifies the predicted first hit and checks the
pinned prefix on ties. Omit the threshold to test unequal populations.
The [optional accelerator](../../../native/hidden_tile_pin.cpp) takes the duration,
a fixed clock and the choice of timing stripe. The [tests](../../../tests/python/hidden_tile/test_hidden_tile_difference.py)
also check the direct inverse, unpacked Rule 30 cones and independent
block replacements.
