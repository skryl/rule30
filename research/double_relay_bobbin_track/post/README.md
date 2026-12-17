# A generated Track digit can travel back west

Select one rank i and one of the 143 [Landing](../../track/landing/README.md)
copies. Write T and A for the actual date and physical site of that
copy, b for its command and k = A−164. Starting at time zero, a
single Rule 30 row delivers b to site 164 and can drive a recurring
alarm at −884. The input patch is in its original position. A flip
of just (T,A) inverts every subsequent receipt and the eventual alarm
decision. No intervention is used in the ordinary run.

This is **one selected rank per installation**. Finding its date and
computing the initial western cells remain external operations. The
result does not solve autonomous dispatch.

## What is installed

[Post.mount](../../../Rule30/DoubleRelayBobbinTrackPost.lean) applies to any
source with A ≥ 164. Preserve every time-zero cell from A−T eastwards.
Compute the rest by the left inverse with two constraints.

* Immediately before the opening, use the history of the two rays
  A−T+s and A−T+s+1 only at s = 0 through T−1.
* At T impose the chosen western supply and the four bits 0110 ending
  at A−1. The next bit comes from the running source.

Equal pairs of strict-past histories give identical western preparations.
This is a dependence statement about the algorithm. It does not assert
that a selected date or its history hides the answer.

For [Track](../../../Rule30/DoubleRelayBobbinTrackPostLanding.lean), A−T
is the tap for 3i+1, strictly negative. The literal input at every
j ≥ 0 survives, as do all earlier command rays and this one at every
tick. All 143 copies of all ranks through i read correctly. Recomputing
the schedule on the mounted row gives exactly the original schedule
through rank i+1. Later command rays can change.

For i at least the initial CTS tape length,
[previous](../../../Rule30/DoubleRelayBobbinTrackPostGenerated.lean) gives
a physical earlier high of rank j that appended this digit. Its
rule position is i−j−length(tape at j), counting from zero. Every
copy of that earlier high occurs strictly before T on this same row.

## Choices of western supply

These are separate installations. Each keeps the same source rays.

* [Infinite](../../../Rule30/DoubleRelayBobbinTrackPostSender.lean) sends
  0110b left indefinitely. The bit is at A−l after l hops, each
  lasting 64,360 + 187,560 n ticks for any fixed n ≥ 0.
* [Fast.selected](../../../Rule30/DoubleRelayBobbinTrackPostFast.lean) takes
  64,360 ticks per hop. Put E = T + 64,360 k + 482. At **every**
  tick from E on, the 16-sample Beacon test at −884 matches exactly
  at E + 36,181 + 68,144 m for m ≥ 0 if b is high. It never matches
  after E on a low. It therefore matches arbitrarily late iff b is
  high, regardless of any earlier matches.
* [Detection](../../../Rule30/DoubleRelayBobbinTrackPostLine.lean) chooses
  n = 391 and the guarded [Courier](../../track_chime/courier/README.md) receiver.
  Its alarm is also exact for existence starting at T, including the
  entire flight. False matches before T have not been excluded.
* [First Trio](../../../Rule30/DoubleRelayBobbinTrackPostJoin.lean) uses the
  same slow hop and then the [recurring handoff](../../track_chime/courier_join/README.md).
  The first event is b. At T + 73,400,320 k + 1,036,004, the latch
  holds 0 for low and 1 for high. Later events are real gate samples.
  There is no identification of those later events with later CTS heads.

Each installation has a blank right exterior and an ultimately
periodic left exterior already at time zero. The [left bound](../../../Rule30/DoubleRelayBobbinTrackPostExterior.lean)
uses a return at a stationary or west-moving boundary. If its second
date is m, the preperiod plus period is at most m+1+2^(2m). This
bound is per installation.

[Script.selected and Script.tests](../../../Rule30/DoubleRelayBobbinTrackPostScript.lean)
apply to the fixed eight-rule interpreter. A triple at i, i+10 and i+20
can be tested using two earlier moving reads and the recurring alarm on
one installation, or using three separate installations and only
recurring detectors. For either test there is a positive triple beyond
any prescribed initial segment iff the interpreted two-counter machine
halts. Both formulations still quantify over selected ranks.

## Small physical check

The [replay](double_relay_bobbin_track_post.py) uses a smaller Quiet
source to fit a complete cone through two probe groups. Both cases use
the same cyclic table (ε, 0, 001) and a single unpadded hop. The selected
digits come from the 001 appended at rank 2. Each diagnostic flips one
bit immediately after sampling the launch.

| Input | Rank | (T,A) | Launch | Unedited receipt | Matched groups at −884 | With flip |
|---|---:|---|---|---|---|---|
| 111 | 4 | (175,165) | 01100 | 01100 | none | 101198, 169342 |
| 001 | 5 | (181,165) | 01101 | 01101 | 101204, 169348 | none |

The executable also checks the original earlier reads, the gate label
at zero and the symbolic Track timing intervals. It does not physically
simulate the enormous Track run. For example payload 010, word 0,
rank 20 and slot 0 already require a 956-bit date. Lean handles the
unbounded times and all ranks.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostFast
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_post
python -m unittest discover -s tests -p test_double_relay_bobbin_track_post.py -v
```
