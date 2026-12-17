# Two physical answers on the eight-rule Latch

On the two input families below the stationary receiver gets a packet
for **both** outcomes. A slow packet means terminal and a fast packet
means live. It can stop at the first clock break. No timeout is
needed to recognize a negative answer.

This is still an **early prediction**. [Lean proves](../../../Rule30/TrackChimeAnswerResult.lean)
that both answers arrive before any of the external moving reader's
commands. The sender computes from the initial pins. Connecting an
unknown-time halt of a general tag computation to a physically
protected return channel remains open.

## Physical input and reply

Use the fixed [Pulse137](../pulse137/README.md) program, tails,
block lengths and ending. In each 548-site block i substitute the
following two pins for the Pulse137 pin. Restore the old pin at
238 + 548i to its background zero. The only variable sites are

| Site | Raw bit | Background |
| --- | --- | --- |
| 194 + 548i | a | 0 |
| 198 + 548i | 1 − b | 1 |

Thus a and b indicate changes to the background, in opposite
directions. At tick seven, **site 196 + 548i holds a AND b**.
[Every block computes simultaneously](../../../Rule30/TrackChimeAnswerSupport.lean).
The first active block transmits, with all later blocks physically
irrelevant to the first reply.

| Pair ab | Gate | Sending tick | Register site | Symbol |
| --- | ---: | ---: | ---: | --- |
| 00 | 0 | — | — | Skip this block |
| 01 | 0 | 73 | 181 + 548i | Slow |
| 10 | 0 | 62 | 180 + 548i | Slow |
| 11 | 1 | 35 | 190 + 548i | Fast |

The [intervention theorem](../../../Rule30/TrackChimeAnswerQuery.lean) picks
the sending block and flips just its computed cell at tick seven.
That reverses the received bit on all three active cases. Even the
intervening ticks before launch are checked. The unmodified
construction uses no edits.

Use the [Duet receiver](../../quick_library/steer_duet/README.md). Compare sites
−137 and 0 every tick. On their first difference, form a byte from
−1 through 6 with the low bit at −1. Its membership in
`{45,69,96,97,226,109,14,36,253}` gives slow. Any other byte gives
fast. The first report is the answer. Later observations need not
repeat it. If every pair is 00, neither symbol arrives.

## Two unrestricted input families

[Programs](../../../Rule30/TrackChimeAnswerPrograms.lean) proves the following
encodings. Both end with a **fixed** 11 block, providing a fast
reply if the preceding blocks are all empty.

* **OR of any finite vector.** Encode each bit c as the pair c0.
  Changing one input bit changes just one raw cell. The first one
  sends slow. The all-zero word, including the empty word, gets fast.
* **XOR of two independent bits.** Use any number of empty blocks,
  then the requested pair ab and the fixed end block. On 00 the end
  block replies. On 11 the AND gate sends fast directly. Exactly
  one high sends slow.

For example, these are the measured ticks when the tested XOR pair
is in block zero. The final column flips the tick-seven AND in the
first active block.

| Pair | First reply | After one physical edit |
| --- | --- | --- |
| 00 | Fast 2534 | Slow 3149 |
| 01 | Slow 834 | Fast 665 |
| 10 | Slow 820 | Fast 659 |
| 11 | Fast 659 | Slow 834 |

## Why this agrees with the eight-rule computation

On **arbitrary** pair streams the logical program computes a
[balance test](../../../Rule30/TrackChimeAnswerLive.lean). Write A for the
number of raised a pins and B for the number of lowered second
pins. The program reaches a terminal cycle exactly when A ≠ B.
Equivalently, it compares the populations of 10 and 01.
Balanced streams reach a phase-one fixed point instead.

Both pins are selected in the first pair of sweeps. Relative to
the all-zero stream they shift the width and the only sentinel in
lane zero by 137(A − B). The two signs can cancel. If they do,
the [same fixed point](../pulse137/README.md) is reached.
If they do not, the [signed shift proof](../../../Rule30/TrackChimeAnswerStop.lean)
shows that halving eventually drops the sentinel and the general
extinction theorem applies.

For OR the imbalance is the number of input ones. For XOR it is
a − b. The end block contributes zero. In both cases imbalance
is equivalent to receiving slow, and to three high moving reads
ten commands apart.

This agreement has a precise limit. On the stream `10 01` the
first active block sends slow while the two shifts cancel, so the
logical program stays live. The first-contact receiver does not
compute the general balance test.

## Replay

```sh
lake build Rule30.TrackChimeAnswerPrograms
make orbit_fast
python -m research track_chime_answer 0010
python -m unittest discover -s tests -p test_track_chime_answer.py
```

The replay uses the exact sparse Latch update, evolves the entire
light cone of every sampled Rule 30 site, and checks every gate
and every receiver tick. Tests cover all sixteen four-bit vectors,
all four XOR choices and their one-cell interventions, plus
arbitrary three-pair streams for the logical balance test.
