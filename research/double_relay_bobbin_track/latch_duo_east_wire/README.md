# A westbound 0110 on the literal Duo row

[Blank](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastBlank.lean) ·
[Wire](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWire.lean) ·
[Wave](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWave.lean) ·
[Intervention](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastIntervention.lean) ·
[Path](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWirePath.lean)

For **each** command of a [Duo](../latch_duo_east/README.md)
emitter, choose any finite number of copies. For each copy separately
specify a westward distance d and a desired phase modulo 143.
At the selected tick T, a horizontal word at a prescribed origin is
0110 on a high head and 0000 on a low. Over the next d ticks it travels
one cell west per tick, with the same four bits at each step.
Every observation uses the same unedited literal Rule 30 row.

The construction needs the moving command clock. It avoids measuring
the actual positions of the dyadic taps. Every receiver has a fixed
column during its flight. Successive receivers are farther east,
even for very large d. The result leaves open a common stationary
detector for all commands. A copy is a recurrence of the same
information at a different ray. We do not infer that changing the
original moving tap causes a new packet at that other ray.

## Coordinates and the two first arrivals

At rank i let U be the board period times 8^i. Put L = 4U+2,
W = 2L+2d+2 and let t be the ordinary literal read date. Compute

    C = floor((t−1)/(4U))
    r = the unique integer in [0, 2^W) satisfying C+7r = 0 mod 2^W
    k = r + 2^W n
    T = t + 28Uk
    A = T − L
    X = A − d

All n ≥ 0 work, including n = 0. Use n ≥ 1 for fresh eastward
positions and the ordered allocation below. At T+j, for 0 ≤ j ≤ d,
the four sites from A−j−1 to A−j+2 give 0bb0 for the actual head b.
In particular site X reads b at T+d. It stays low from T until
the following first high.

| Actual head | First high at X | Values at X from one tick before that high |
|---|---:|---|
| 1 | T+d | 0110 |
| 0 | T+d+4U | 0110 |

The one-tick lead in the last column requires a positive arrival
delay. At d = 0 on a high we only claim the values starting at T.
The alternate arrival on a low is real. Searching for 0110 at
unrestricted times would accept both outcomes.

Changing the site A alone at T reverses the sample at T+d,
preserving all earlier silence at X from T onwards. On a high the
edit delays the first arrival to T+d+1, as the second high remains.
On a low it launches a high arriving at T+d. These are diagnostic
experiments on the packet. The ordinary arrivals use no edits.

## Why the packet exists

A nonempty Queue tape b::u has body 4+2b+8·body(u). Thus
t = 1+U(8+2b+8·body(u)), and C = 2+2·body(u) ignores b.
The retry has a simple age identity

    T = 1 + 2Ub + 4U(C+7k).

Let c = 1+2Ub. The right-moving frame at T agrees through the
required western width with the frame at c. This follows from
dyadic periodicity and strict decrease of the tap coordinates.
Specifically `Blank.profile` covers every site at or east of the
sampled tap minus W. The literal seed has leftmost high at zero.
At c its leftmost high is at −c, hence in the moving frame at −2c.
Back in the physical row at T it reappears at T−2c. This is A on
a high and A+4U on a low. The intervening western cells are blank
to the full width needed by the cones through both arrivals. Rule 30
propagates that front west at speed one. At age at least two, the
first three cells beginning with the leftmost high are always 110.

For smaller windows [Pair](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastPair.lean)
gives a separate test. With W ≥ 2d+1, put two columns d+1 and d
sites west of the original moving tap. They contain a high during
the first d+1 ticks exactly when the head is high. The proof works
because two columns that both remain zero force zeros throughout
their initial backward cone.

## Ordered copies and cost

[Order](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWireOrder.lean) and
[Phase](../../../Rule30/DoubleRelayBobbinTrackLatchDuoEastWirePhase.lean) feed
`Blank.Path.selected`. Every T retains t modulo seven and equals one
modulo 2^20 for a tuned payload. For all copies through
the current rank use the prefix maximum Q of the widths plus one,
taken over all copies of all ranks through this rank. More precisely,
let M be the total number of allocated copies through the rank.
For zero-based local copy j put

    n = 2^(Q−W) (143M + 143j + s),   0 ≤ s < 143.

Exactly one s attains each requested (38+X+39(T+d)) mod 143.
`Path.within` and `Path.distinct` place the later site strictly
beyond the preceding end time, including two ticks after the
late arrival. These formulas incur enormous delays exponential
in W, which already grows exponentially in i.

## Independent checks

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchDuoEastWirePath
python3 -m research double_relay_bobbin_track_latch_duo_east_wire
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_latch_duo_east_wire.py
```

The [replay](double_relay_bobbin_track_latch_duo_east_wire.py)
works with the exact compressed retry index. With a = C mod 2^W
we have 7r = h·2^W−a for one h between 0 and 7. This makes
residues practical even for the full Duo clocks.
The [tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_latch_duo_east_wire.py)
also replay the physical front on a separate single-cell seed with
unit clock and test dates 9 and 11. For d = 1 the launches are at
262145 and 262147. The first arrivals are five ticks and one tick
later respectively. This small check evolves Rule 30 directly in
the required light cone. Full Duo dates are checked arithmetically,
with the complete physical argument in Lean.
