# How far west must a moving mask reach?

A speed-one detector can mark a chosen generated command exactly.
There is a sharp limit on how near the header it can stay. There
is also a separate obstruction to using the tap values themselves
as a permanent veto.

## Exact reach

Use a Binary Queue clock c with stride P and taps numbered from
zero. At ordinary tick t a moving site i means physical site i+t.
Assume the detector starts at initialization and sees no elapsed
time or externally selected phase. It evaluates the same condition
on the movie starting at each tick. A finite pattern on the current
row is one example.

Take a target command k **strictly after** consuming the original
tape w. Let v be the current tape, L its length and e the elapsed
strobe count. For the first match to occur at physical tick P·e,
the detector must reach at least as far west as tap r.

| Current tape v | Required rank r |
| --- | --- |
| Contains a zero | k + L + 1 |
| All ones, with initial Binary age greater than 2ᵏ | k + L + 1 |
| All ones, with initial Binary age at most 2ᵏ | k + L + 2 |

The empty tape counts as all ones. In particular, if the input was
consumed at least three commands earlier, the first empty read
requires rank k+2. A singleton zero requires rank k+2. Both `00`
and `10` require rank k+3. Knowing the head at rank k+1 alone
cannot provide that timing.

The Binary age formula gives `2^r ≤ e < 2^(r+1)`. Shift the entire
movie earlier by P·2ʳ ticks. **Every cell strictly east of tap r
agrees at every future tick**, while the tap itself differs.
This is an earlier copy even for a detector that could see the
whole future of that eastern region. More generally, the entire
suffix starting m cells west of the header repeats in P·2ᵐ ticks.
A fixed reach from the header therefore fails on sufficiently deep
generated commands, including those in [Ladder](../ladder/README.md).

The bound is attained on any power-of-two stride with a blank east.
A finite current-row match from tap r to the eastern roof suffices.
On a unit-stride clock, just the r+1 taps numbered 0 through r suffice.
These positive masks are tailored to a target and a board.

## Why a second condition is needed

**Every** finite tap vector occurs on **every** Queue clock. To
set the next bit, keep the current strobe count or add 2ʲ to flip
tap j. Earlier taps stay fixed. This constructs a match for any
prescribed j-bit vector in fewer than 2ʲ strobes. The boards need
not share an orbit or header.

Thus any nonempty test of finitely many canonical taps alone fires
on every productive board too. A clock marker can use these phase
bits. Permanent silence requires other information. This argument
does not cover detectors using non-tap cells, stored history,
stationary columns, or changing offsets.

## Verification

* [Earlier movie and exact period](../../../Rule30/QueueDialReach.lean)
* [Tap synthesis and sparse mask](../../../Rule30/QueueDialReachTaps.lean)
* [Binary rank calculation](../../../Rule30/QueueDialReachAge.lean)
* [Finite dyadic mask](../../../Rule30/QueueDialReachMask.lean)

Run `lake build Rule30.QueueDialReachMask` and
`python3 -m research queue_dial_reach`. The finite check enumerates all
2,048 vectors of eleven taps on each of the four Square orbits.
