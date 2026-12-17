# A changing countdown drives a second counter

Choose any nonnegative A and B and any finite word to keep. A unary
marker moves toward B. At each command a single cell shows whether the
current A is zero. One tick later the same gate has written B's new
parity. Every selected higher digit also completes its physical write
before the next countdown starts. The whole updated row supplies the
next command.

| A now | Next A | Next B | Duration in ticks |
| --- | --- | --- | --- |
| Positive | A − 1 | B | 1 |
| Zero | Capacity | B + 1 | P(4B+7) − capacity |

A single initial patch on blank tails runs indefinitely. The capacity
can be chosen large enough for any input A. B has no upper bound. The
word is independent of the two numbers and survives every command.

There are also **unbounded countdown lengths on one orbit**. Each
digit of B has its own longer countdown and an associated high
quotient. At arbitrarily great depths and arbitrarily late times any
specified pair of values occurs there. The levels share one count.
Observation times and levels are specified mathematically. The
construction has no program that freely selects levels, no stationary
halting detector and no proof of universality.

## What to watch

```sh
make orbit_fast
python3 -m research compass_tally 1 0 --data 10 --laps 3
python3 -m research compass_tally 1 6 --data 10 --fork 0
python3 -m unittest tests.python.compass.test_compass_tally
lake build Rule30.CompassTallyFork
```

For the first example the base capacity is nine. At tick t the parity
is at site t in active-low polarity. The zero flag is at site t+2.
Here are selected base-level observations. At every tick between
1,784 and 1,793 the count B remains one. The last column is the raw
bit at site t+1 on the following tick.

| Tick | A | B | Flag | Old bit | Written bit |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 | 1 | 1 |
| 1 | 0 | 0 | 1 | 1 | 0 |
| 1,784 | 9 | 1 | 0 | 0 | 0 |
| 1,792 | 1 | 1 | 0 | 0 | 0 |
| 1,793 | 0 | 1 | 1 | 0 | 1 |
| 4,600 | 9 | 2 | 0 | 1 | 1 |
| 4,609 | 0 | 2 | 1 | 1 | 0 |

When B is three at tick 8,440, three countdowns are active. The
amounts 9, 10 and 11 are distances to three different receiving
cells. Their high quotients are 3, 1 and 0. Their zero flags rise at
ticks 8,449, 8,450 and 8,451. The three writes are 1, 1 and 0, the
complemented low digits of four in increasing significance order.

## Geometry and clock

A ray r occupies site t+r at tick t. One step in these coordinates
XORs each bit with the OR of its next two higher neighbors.

Start a reference train from a 1, the k payload bits in order, and
a 1 on sites 0 through k+1. Its right side from site zero returns in
p = 2^max(1,k) ticks. Choose a width n at least the initial A, and set
i = 2n+4 and P = p·2^i. Let D(j) be the distance from zero to the nearest
one below zero at reference time P·2^j, in ray coordinates. These
distances increase strictly and satisfy

```text
i+j < D(j) < 2P·2^j.
```

Use capacity C(j) = floor((D(j)−3)/2) and write C = C(0).
The physical parity ray at level j is r(j) = D(0)−D(j).

For an input A,B advance the reference row to the phase

```text
F(B) = (B+1)(2B+3)
s    = C+1−A
T    = P·F(B)+s
```

and move its ray origin to D(0). The whole patch extends from
D(0)−2T through D(0)+k+1. This preparation uses no requested number
of commands. The Lean encoder accepts width, A and B written least
significant bit first, with a 1 before each bit and a 0 after each
field, then the payload. It raises an insufficient width to A.
The replay also allows a smaller width when A fits its actual capacity.

The difference F(B+1)−F(B) equals 4B+7. For every j with 2^j
dividing B+1 the time until the next countdown is long enough for the
carry to reach ray r(j). The extra time is important for a complete
write before resuming. Intervening states during a zero command can
contain other signals. The clock specifies which states are observed.
No operation is applied to the physical row during the wait.

## How the zero test acts

Above the parity ray the first two ones are at W+2A and W+2A+1,
where W = D(0)−2(C+1) is 1 or 2. Each tick while A is positive
moves the pair down two rays. At W and W+1 the two cells are both
zero until A is zero, when both are one. Ray 2 alone equals the
OR of rays 1 and 2. Rule 30 therefore writes the old parity XOR
that flag into ray zero in one tick. The next command receives
exactly this bit.

A clear interval from the pair down to r(j) occurs exactly when
2^j divides B+1. At such a ray the old bit is the complement of
digit j of B. In half the distance from W rounded up the raw cell
holds the old bit XOR the flag. When A is positive the advancing pair
arrives A ticks later and toggles the bit. Removing only the two
ones at the tip of the marker in a comparison prevents that toggle.
The higher logical digits above the first zero of B survive the carry.

The next countdown addressing digit j begins at B+2^j. It receives
the written bit, and on each decrement that bit controls an XOR on
the adjacent lower cell. Even a replacement of the write and all
lower data would deliver the replacement bit to that XOR.

## Nested use and one-cell comparison

At a level-j entry, B = 2^j(H+1)−1 for some H. The marker has
C(j) ticks to go. The same zero test acts at ray r(j)+2 and
increments H. Its next full entry is at H+1. These statements are
whole-row identities. Lower levels can restart while a higher level
is waiting. For a prescribed countdown A and quotient H, increasing
j gives room for A and makes the required entry arbitrarily late.
This is the sense in which both observations are unbounded on one
fixed orbit.

The second example starts from A = 1 and B = 6. It compares the
ordinary output with one edit at tick 2, site 2. At the next entry
at tick 7,928 the ordinary bit holds the adjacent cell while the
replacement toggles it. The first departure of a moving two-cell
scan from 01 occurs 12 ticks after entry in the ordinary run and
10 in the edited run. The difference in departure times can be
arbitrarily large, even for edits of one fixed digit. The edited
row need not satisfy the counter invariant.

## Reading and verification

The decoder knows n and k. It locates the rightmost one to find the
header and uses the marker distance to recover A. Finishing a header
period on its upper side recovers all k payload bits. A calibrated
read at one tap per digit gives F(B) to any requested precision.
Since F(b+d)−F(b) is d times an odd number, this also determines B
to the same precision. An initial radius plus twice the elapsed ticks
suffices to recover the complete count and payload at any base command.

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Tally`.

| Files | Main results |
| --- | --- |
| [Clock](../../../Rule30/CompassTallyClock.lean), [Layout](../../../Rule30/CompassTallyLayout.lean), [Gate](../../../Rule30/CompassTallyGate.lean) | `inverted`, `Board.step`, `Board.operation` |
| [Carry](../../../Rule30/CompassTallyCarry.lean), [Handoff](../../../Rule30/CompassTallyHandoff.lean) | `Board.selected`, `circuit`, `complete`, `nearest`, `handoff`, `unbounded` |
| [Read](../../../Rule30/CompassTallyRead.lean), [Header](../../../Rule30/CompassTallyHeader.lean), [Recover](../../../Rule30/CompassTallyRecover.lean), [Encoding](../../../Rule30/CompassTallyEncoding.lean) | `Board.update`, `retained`, `exact_read`, `simulation`, `prepare`, `loop` |
| [Depth](../../../Rule30/CompassTallyDepth.lean), [Levels](../../../Rule30/CompassTallyLevels.lean), [Fork](../../../Rule30/CompassTallyFork.lean) | `Board.levelStep`, `returns`, `levelRead`, `allPairs`, `retainedAtDepth`, `Board.large` |

The [tests](../../../tests/python/compass/test_compass_tally.py) cover whole small rows,
the independent word, nested carries, marker removal and single-site
edits. A separate AVX-512 replay with width zero, payload `0`, both
counts initially zero and 63 further countdowns checked 765 decisions
through the write at tick 264,107. The [replay](compass_tally.py)
is a finite check. The unbounded statements come from Lean.
