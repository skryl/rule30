# One Heddle entrance and the speed of incoming data

[Feed](DOUBLE_RELAY_BOBBIN_TRACK_HEDDLE_FEED.md) places one selected
moving tag command at a stationary gate. Changing only the appointment
times cannot turn this into repeated direct delivery of unboundedly many
commands. Three separate constraints apply.

* One Rule 30 orbit admits the full [Heddle](DOUBLE_RELAY_BOBBIN_TRACK_HEDDLE.md)
  entrance at just **one possible spatial origin**. Once it appears, all
  later entrances occur exactly eleven ticks apart.
* On the Feed installation, the selected rank is the **only** command
  at the usual reader dates that can use the same plug length, even if
  the gate is sought elsewhere. Even allowing arbitrary later full
  turns of the next rank, no port at or below site 34 can receive that
  adjacent rank at another full entrance.
* From any genuine nonempty launch onward, every moving payload ray
  eventually lies east of even a half-speed observer. An intervention on
  these rays must have a growing delay to affect such an observer.

These results concern the complete western entrance and the original
Queue data rays. They leave open relays with growing delay, copies at
other sites, and receivers with a different western contract.

## Two short physical checks

Let origin i mean the register is at i+2. If Heddle is ready there,
then two ticks later the bits at i−3 and i−146 differ. The same
disagreement recurs every eleven ticks. Any full entrance farther east
would force these two bits to agree throughout its future because both
would be on its strict period-143 west. This holds in either chronological
order. At the same origin two successive three-bit words at sites
−3 through −1 identify phase zero uniquely.

For every positive integer d, compare the eight sites with offsets −8
through −1 after d ticks to the sites d places west on the entrance
row. At least one pair differs. The
[finite table](Rule30/DoubleRelayBobbinTrackHeddleUniqueWave.lean)
checks all 143 residues using only the strict west and its three
boundary cells. Offset −8 is needed for d = 94 in this particular
test. This argument uses no constraint on the initial register or
on any eastern cell.

Suppose the entrance is at time A. Write P for a moving Queue clock's
positive stride and R(r) for its rightmost initial ray that changes
after D = P × 2^r ticks in right-moving coordinates. This comparison
point advances at exactly one site per tick. At A it must be at
least as far east as the discrepancy just exhibited. Thus

```
R(r) ≥ i − A − D − 8.
```

Here R(r) is the initial coordinate of the moving ray. Its site at
tick t is R(r)+t.

## Adjacent commands

For rank k the head ray is r = 3k+1. A full turn is a multiple of
D ticks. The ordinary Reader appointment is such a multiple, and
the next rank uses 8D. When P is a power of two, two chronological
full-turn appointments admitting Heddle are separated by a positive
multiple of both D and 11. Their separation is at least 11D.

If the second ray arrives at offset q from the station, its
discrepancy bound gives a separation of at most `8D + q + 8`.
Consequently **q + 8 ≥ 3D**. This excludes all q ≤ 34 for Feed,
whose P is at least 16777216. This part does not need either
appointment to follow the command's actual launch. It concerns
adjacent ranks and complete entrances, not arbitrary subphases.

## Retiming, displacement and causal delay

More generally take any clock, including an initial strobe age E.
Let w be a nonempty queue at launch index j. In the ordinary reader
j = 3k. The launch condition for a read at any tick t is

```
t + P E ≥ P × 2^j × (body(w) + 1).
```

The base-eight digits of body are 4 and 6, head first and least
significant. Write X for the site of a ray at t and H = X−i+A+8.
Combining the launch inequality with the discrepancy bound gives

| Rays | Bound |
| --- | --- |
| Every r below j+3·length(w) | H ≥ P × 2^j − P E |
| All except the final seal ray | 2H ≥ t + P × 2^j − P E |
| Head at r = j+1 | H ≥ 3P × 2^j − P E |
| Same head | 5H ≥ 3t − 2P E |

The stronger head inequality is
`m (t−H) ≤ 2(t+P E)` for any m ≤ body(w)+1. For an increasingly
long tape the guaranteed fraction of absolute time in the head's
displacement tends to one. No upper bound on word length is used.

For a causal test edit any subset of the payload rays at tick t. If
a cell z differs s ticks later, at least one edited site lies at or
below z+s. For an observer satisfying `2(z−i) ≤ t+s+b` this implies

```
P × 2^j ≤ 3s + 2A + 16 + P E + b.
```

In particular a fixed delay and bounded b cannot work through an
unbounded sequence of launches. The argument also covers simultaneous
edits on the intervening guard rays. The final seal ray has the weaker
first bound in the table.

## Verification

Lean uses namespace `Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique`
and file prefix `Rule30/DoubleRelayBobbinTrackHeddleUnique`.

| Modules | Main results |
| --- | --- |
| Site, Wave | `signal`, `site`, `visits`, `difference`, `wave` |
| Queue | `tap`, `allRays`, `command`, `escape`, `protectedSite` |
| Speed | `fast`, `growingSpeed`, `headDelay`, `delay`, `half` |
| Feed, Adjacent | `retime`, `width`, `selected`, `nextContact`, `feed` |

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleUniqueSpeed Rule30.DoubleRelayBobbinTrackHeddleUniqueAdjacent
python3 -B double_relay_bobbin_track_heddle_unique.py --table
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle_unique.py
```

The replay measures actual rightmost differences on one Heddle
orbit with blank eastern data. For the one-symbol word 0 at stride
one, the first five launch times are 5, 40, 320, 2560, 20480.
The observed head coordinates are 3, 34, 306, 2539, 20452. This
checks geometry at those ages. The replay does not apply appendants.
The tests also compare scalar light cones, reconstruct the 143
witnesses and verify the phase obstruction with several eastern inputs.
