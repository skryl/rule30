# A stationary decision from 392 sites east

At tick 847, site 8 holds the bit originally at site 392.
That newly generated cell controls the decision at site 2 eleven ticks
later. Replacing only site 8 with either value u gives the answer NOT u
on both original inputs. The ordinary orbit needs no such intervention.

**Watch site 2 on every tick for the word `1011`.** If the input is zero,
the word starts at 858, 869, 880 and every eleven ticks thereafter.
If the input is one, the word never occurs. Both column histories agree
through tick 852, even with different arbitrary continuations beyond the
installation.

## Board

Use the ordinary [Heddle](../heddle/README.md) periodic
west. Sites 0 through 37 are the 38 bits of `0x219f70997a`, least
significant first. Sites 38 through 1036 are zero except for the input
at site 392. Sites 1037 and higher are free.

| Input | Returns 0 through 76 | Return 77 at tick 847 | Return 78 onward |
| --- | --- | --- | --- |
| 0 | L | F | H forever |
| 1 | L | L | L forever |

Each entry describes eleven samples starting at the return. In time
order L is `00010011110`, F is `00010001000` and H is `10111111110`.
In particular the low input gives no sampled high before return 78.
The quiet route enters the previously certified
[low invariant](../heddle_hold/README.md) at tick 1001.
The positive case follows from an unrestricted settling theorem.

## The unrestricted limit and a two-site decision

For **every** eastern continuation at a Heddle entrance, a high at
any return n ≥ 7 forces high at every later return. This threshold is
sharp. With sites 0 through 79 equal to `0x10f683a` padded with high-end
zeros, the sixth return is high and the seventh is low, regardless of
the remaining sites.

From return 8 onward only three kinds of eleven-tick block occur.

| Current and next bit | Site 2 | Site 3 while low |
| --- | --- | --- |
| 0 to 0 | L | `11110010101` |
| 0 to 1 | F | `11110111001` |
| 1 to 1 | H | unrestricted by this table |

When the register is low at such a return T, the next result equals
`x4 AND NOT x8` at T. It also equals site 3 at T+5 and the complement
of site 2 at T+6. On every ordinary rise, clearing site 4 alone or
setting site 8 alone prevents that next high. The edited row may
subsequently rise. For the particular input at 392, both directions
of control by site 8 at tick 847 are verified.

The proof pulls allowed sets of words on sites 1 through 16 back through
ordinary Rule 30 using [parallel prefix preimages](../../../Rule30/CenterMasks.lean).
At each tick both extensions at site 17 must pass. The Heddle boundary
fixes site 0 except on phase ten, where it is the complement of site 1.
A single calculation checks the seven-round condition and all three
profiles after eight rounds. The Python test independently pushes the
sets of 17-site prefixes forward and checks every possible continuation.

The threshold bounds the **last possible falling transition**. It gives
no upper bound on the time of the single later rise. The specific date
858 is a finite witness. General unbounded first-rise timing is open.
A repeated stream of independent bit values on these return samples
is ruled out under this unchanged Heddle control.

## Verification

The namespace is `Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle`.

* [latch](../../../Rule30/DoubleRelayBobbinTrackHeddleSettle.lean),
  [optimal](../../../Rule30/DoubleRelayBobbinTrackHeddleSettleSharp.lean),
  [profile and predict](../../../Rule30/DoubleRelayBobbinTrackHeddleSettleView.lean)
  and [two and veto](../../../Rule30/DoubleRelayBobbinTrackHeddleSettlePort.lean)
  cover all Ready rows.
* [only, quiet and output](../../../Rule30/DoubleRelayBobbinTrackHeddleSettleDistant.lean)
  establish the one-site input and exact sampled responses.
* [contact and use](../../../Rule30/DoubleRelayBobbinTrackHeddleSettleHandoff.lean)
  verify the generated input at tick 847 and the one-site intervention.
* [trace, first and alarm](../../../Rule30/DoubleRelayBobbinTrackHeddleSettleAlarm.lean)
  establish the complete histories, earliest disagreement and every
  detector occurrence.

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleSettleAlarm
python3 -m research double_relay_bobbin_track_heddle_settle --check
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle_settle.py -v
```
