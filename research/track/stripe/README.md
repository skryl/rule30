# Starting a queue at the first low at site zero

[Stripe](../../../Rule30/TrackStripeResult.lean) starts the stationary external
receiver from a raw Rule 30 event. The first low at site zero gives
the start time. The next bit at the same site gives the complement of
the first queue symbol. This holds over all nonempty tapes. Both
symbols and their complements also arise at physical collisions for
**every command, starting at command zero**.

This startup event is present even on computations that run forever.
**The eventual halt is still recognized externally.** The input is
encoded in the width of a single alternating interval, which can be
exponentially large. The event theorem does not realize the receiver,
its memory or its reply wire inside binary Rule 30.

## Input, timing and the first head

Write the queue as an octal number L, least significant digit first,
using 4 for low and 6 for high. The time-zero row has alternating
bits from −L to zero, with both endpoints high and the exterior
blank. The unique initial `001` ends at −L. For example, tape `0`
gives L = 4 and the row below.

```
site     −6 −5 −4 −3 −2 −1  0  1  2
bit       0  0  1  0  1  0  1  0  0
```

An initial difference in the word always changes L. The
[separation proof](../../../Rule30/TrackStripeDistinct.lean) excludes any
common future complete row, even after arbitrary translation.

At every raw generation a, put q = −L+a. The
[three bits ending at q](../../../Rule30/TrackStripeTrigger.lean)
alternate between `001` on even ticks and `110` on odd ticks.
The untouched alternating region to the east keeps site zero
high until the first low at generation t = L+2. The
[head theorem](../../../Rule30/TrackStripeHead.lean) gives these fixed
observations for a first symbol b.

| Raw generation | Site | Value |
| --- | --- | --- |
| 0 through t−1 | 0 | 1 |
| t | 0 | 0 |
| t | −1 | complement of b |
| t+1 | 0 | complement of b |
| t+2 | 1 | b |
| t+4 | 3 | complement of b |

A westward auxiliary pulse emitted at the first low arrives at the
original marker −L at t+L = 2(L+1). The receiver accepts the packet
arriving then and all subsequent packets. This replaces both the
moving bank of startup dividers in [Native](../native/README.md) and the
per-bit installation counters in [Seed](../seed/README.md). The permanent
dividers used for later commands in [Cable](../cable/README.md) remain.

## A scan every tick

Start one observation at q on every positive generation a. Read
q itself. After m ≥ 1 ticks read q−m+1 and then q−m, stopping at
the first low. Odd launches stop immediately. The eastward frame
returns every two ticks on the stripe and two extra sites to its west.
This [two-tick return](../../../Rule30/TrackStripeBand.lean) supplies the
clock for the remaining launches.

The [scan theorem](../../../Rule30/TrackStripeScan.lean) proves that the first
low has offset Dⱼ for j the number of factors of two in a. D₀ = 0,
D₁ = 3 and the offsets strictly increase. Every scan finishes by
elapsed time a. Its packet continues west and reaches −L exactly
at generation 2a. In particular the starting pulse meets packet
a = L+1. A later halt reply travels back to lab site zero.

Each offset remembers whether a scan has ended there before.
The observation carries a count modulo three of occupied offsets
passed before the interruption. High means this count is zero.
Fresh means the interrupted offset was unoccupied. The
[packet theorem](../../../Rule30/TrackStripePacket.lean) gives the exact
two flags required by the ordinary stationary receiver. As sequences
indexed from packet one these flags are independent of the input.
The first low at site zero selects the appropriate starting packet.

## Physical contacts, external selection

At any nonempty command k let A be its current launch age and
F = 8ᵏ. The queue head b and its complement occur at the impacts
on the A+F and A+3F sweeps. At d = D₍₃ₖ₊₁₎, the first of these
launch rows has the following interval from q−d to q.

```
complement of b    d−1 zeros    1
```

The outer bits travel toward one another across zeros. Rule 30
computes b at the meeting after ⌈d/2⌉ ticks. The second launch
produces the complement. The [selection proof](../../../Rule30/TrackStripeRead.lean)
equates the first impact to the actual high flag used by the receiver.

At a selected launch the fresh flag is equivalent to an empty
queue. Other fresh flags occur even on infinite computations.
Selecting the active command still requires the external receiver.

For every nonempty word and cyclic program, Lean proves that the
observer sends an eventual report exactly when the computation halts.
For every encoded input of the fixed interpreter, halting implies
one report time and nonhalting implies silence at every time and
both physical trials at every command. The theorem concerns the
event protocol. The replay is independently tested.

## Replay

```sh
make orbit_fast
python -m research track_stripe
python -m research track_stripe --literal --until 500
python -m unittest discover -s tests -p 'test_track_stripe.py'
lake build Rule30.TrackStripeResult
```

Scalar and accelerated runs with cyclic rules `0`, `10` agree through
66,000 generations. The impact column gives generation, site and bit
for the first generated symbol.

| Tape | First low at zero | Receiver starts | First generated impact | Auxiliary reply at zero |
| --- | --- | --- | --- | --- |
| 01 | 54 | 106 | 2568, 2500, 1 | 65598 |
| 11 | 56 | 110 | 19843, 19778, 0 | None through 66000 |
