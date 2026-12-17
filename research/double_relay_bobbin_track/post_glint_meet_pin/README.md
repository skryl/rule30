# Two flying Track letters start or preserve an eleven-tick clock

Two individual cells travel toward one another across the original gap
between the live letters of a [Track.Nineteen](../../flare/track_coincide_early/README.md)
input. They collide after an arbitrarily long flight. Rule 30 produces
equality at the midpoint, then NOR two ticks later. That new bit drives
the [Pin](../../flare/pin/README.md) receiver. Site 2 first reads `00` exactly on
the inputs for which the cyclic tag tape eventually empties.

A receiver that missed that event can start on **any later tick**.
Read sites 1 and 2 together and compare with their values eleven ticks
later. A mismatch occurs again on every halting input and never on an
infinite one. The ordinary evolution has no interventions or timed reads.

## One layout for all four choices at each width

Take q = 2^r and a binary word w of length 9q. Require zeros at
indices 0, 4q and 8q. Write a = w[2q] and b = w[6q]. All other letters
are unrestricted. Use the eight-rule Track program with payload
nineteen ones and its ordinary X-record encoding of w.

Set p = 208q − 24 and T = 2q + 2. From site p − T eastward place
the little-endian bits of

```text
2 + 4a + (1 − b) · 2^(2T − 2)
```

To its west use the Pin preparation for the **same inert word 2**
at every choice of a and b. This preparation depends on q. The
periodic left background has period 143 and the right tail is zero.

| Physical tick | Sites | Values |
| --- | --- | --- |
| 0 | 206q − 24 and 210q − 24 | a and NOT b |
| t < 2q | 206q − 24 + t and 210q − 24 − t | a and NOT b |
| 2q | p | a equals b |
| 2q + 1 | p + 1 | a |
| 2q + 2 | p | NOR of a and b |

The right-moving packet alternates between the packed words 2 and 3,
or 6 and 5. Its low bit and the OR of its first two bits are shared by
all choices of operands through tick T − 1. The left-moving signal
crosses the zero gap. This allows the entire region strictly west of
p at T to be proved identical on all four inputs. Pin accepts any
continuation east of the NOR.

On 00, the first empty command is 360q. The first `00` at site 2
ends at d = T + 2p − 3 = 418q − 49, the first missing high of the
eleven-tick clock. On 01, 10 and 11 the clock stays intact forever.
The command and physical times are separate scales. On the positive
run, for every restart s ≥ d and every candidate period g > 0, some
k with 2k ≤ s − d + g + 78 distinguishes the pair at s + k from
the pair at s + k + g.

## Two causal checks

* At any of q even dates t = 0, 2, …, 2q − 2, changing just the moving
  a cell at 206q − 24 + t produces **the entire row** of the opposite
  a branch at that tick. The earlier history at site 2 is unchanged.
  With b = 0 this exchanges a perpetual clock and a recurring alarm.
* At tick T, changing just the newly generated NOR at p reverses the
  stationary verdict on every input. The first-date assertion includes
  the whole physical history before the edit.

The receiver sees no word width, testing schedule or operand values.
The encoder uses width and two input projections. This physically
transports the selected letters, extending [Meet](../post_glint_meet/README.md)
to a permanent quiet alternative. [Rally](../../track_chime/rally/README.md)
permits an arbitrary number of preplaced contacts. Here the single
contact is computed from two incoming flights. Delivering an
unknown-time signal from an evolving general queue remains open.

## Proof and replay

The [source theorem](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetPinSource.lean)
is `Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match.source`.
In that namespace `literal`, `travelling`, `collision`, `restart`,
`alarm` and `complete` give the locations, timing and detector laws.
[PinEdit](../../../Rule30/DoubleRelayBobbinTrackPostGlintMeetPinEdit.lean)
proves `edit`, `intervention`, `later` and `window`.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostGlintMeetPinEdit
python3 -m research double_relay_bobbin_track_post_glint_meet_pin 000000000
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_post_glint_meet_pin.py
```

The example places the two cells at 182 and 186. Equality appears at
tick 2 and NOR at tick 4, both at site 184. The raw cyclic tag run
empties at command 360 and the physical double zero ends at tick 369.
The tests compare independent cyclic tag and physical evolutions,
cover all 64 width-nine inputs, vary filler through q = 16, exercise
each even intervention date through q = 8 and cross-check the packed
evolution against direct light cones.
