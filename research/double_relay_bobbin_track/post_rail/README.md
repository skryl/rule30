# How far a copied 0110 can travel

Each high on the [literal Duo source](../latch_duo_east_wire/README.md)
has retries that send a horizontal 0110 west for any chosen finite
distance. Choosing more distance moves the launch farther east.
[Rail.slot](../../../Rule30/DoubleRelayBobbinTrackPostRailDuo.lean) gives the
**exact maximum distance** for a given launch, including any attempt to
extend the flight beyond the planned receiver.

On a tuned Duo input no such unbroken 0110 can reach any site at or
west of 3069. After halting there are arbitrarily late high commands
for which **every** retry stops strictly east of two thirds of its
departure coordinate. Consequently no single fixed post can receive
all these packets. This applies to the
[compiled two-counter machine](../../../Rule30/DoubleRelayBobbinTrackPostRailResult.lean).
A changing shape, a relay partway along the flight, a different
preparation or a detector needing only a subset of highs remains open.

## Two exact local tests

Take the leading high at A. Let G count consecutive zeros immediately
west of A. These statements apply to arbitrary rows.

* With 0110 beginning at A−1, the same word is present after each of
  the first j westward steps **iff G ≥ 2j+1**.
* Retain all cells west of A, set either bit at A and choose any
  eastern continuation. The chosen bit appears unchanged at every
  step through j **iff G ≥ 2j**. In fact one high and one low trial
  with those same western cells suffice to force this clearance.

In the first test the extra zero keeps the leading boundary intact.
[Clearance](../../../Rule30/DoubleRelayBobbinTrackPostRail.lean) uses the local
rule backwards. An advancing high with a zero before it forces the
next western cell to be zero too. Every subsequent step forces two
more initial zeros. [Packet](../../../Rule30/DoubleRelayBobbinTrackPostRailPacket.lean)
recovers the last zero from the leading boundary at tick j. The tests
require persistence at each hop. A coincidence at the destination
alone would be weaker.

## The exact obstruction on the orbit

Write P for the board period, i for the padded command index, U = P·8ⁱ,
and c = 1+2U for the early high front. A high retry has launch date
T = c+D and coordinate A = T−2c. Write

    D = P · 2ʳ · (2m+1).

The [dyadic tap](../../../Rule30/DoubleRelayBobbinTrackPostRailGap.lean) at r
changes under this delay. Every cell to its east in the moving frame
keeps the early value. The retry construction places the tap west
of the early front at −2c. It must therefore be high at launch, and
everything strictly between that tap and the front is zero. If the
tap has moving coordinate −R, this proves G = R−2c−1. In particular
the odd multiplier can change the launch site while leaving the
available distance exactly the same.

Because R < 2P·2ʳ, even a raw wire must end at X > D−P·2ʳ.
For a [phase-two high](../../../Rule30/DoubleRelayBobbinTrackPostRailPhase.lean)
the tuned clock gives c ≡ 3 and T ≡ 2 modulo 7. Thus D ≡ 6.
A power of two has residue 1, 2 or 4, so 2m+1 ≥ 3 and X > 2D/3.
The high corresponding to offset 10 in each terminal cycle supplies
this case.

Even when D itself is dyadic, the
[synchronized leading strip](../../../Rule30/TransitSync.lean) contains a high
at one of offsets 6141, 6142 or 6143 after 98304 ticks. Comparing ages
1 and 1+P·2ʳ therefore gives R+6139 ≤ 2P·2ʳ. All tuned launches are
large enough for [this bound](../../../Rule30/DoubleRelayBobbinTrackPostRailWall.lean),
giving X ≥ 3070 in every case.

## Replay

The [small replay](double_relay_bobbin_track_post_rail.py) evolves
one live seed with unit strobe. At c = 3, delays 64 and 192 give
different departure sites, 61 and 189. Each has exactly eight western
zeros. The editable bit lasts four steps, while the full 0110 lasts
three. Both first failures are checked directly. Tests also exhaust
western strips through six hops and check compressed Duo delays on the
tuned payload 001. The large literal Duo orbit is covered by Lean.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostRailResult
python3 -m research double_relay_bobbin_track_post_rail
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_rail.py -v
```
