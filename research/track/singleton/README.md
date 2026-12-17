# The final three high commands lower one moving tap

For the eight-rule Track compiler, one Rule 30 row now exposes all
three singleton events on the **same moving ray**. The first precedes
exhaustion by 30 raw commands. Two successive appends and rereads supply
the others. Every nonhalting input keeps the tested bit high at every
canonical visit. An external reader still locates those visits.

[Track Three](../../double_relay_bobbin_track/three/README.md) supplies the terminal
source states. If the queue first empties at command H, the following
events are forced on compiled inputs.

| Command | Phase | Raw queue before command | Moving rank |
| --- | --- | --- | --- |
| H − 30 | 2 | `1000000000` | 3H + 1 |
| H − 20 | 4 | `10000000` | 3H + 1 |
| H − 10 | 6 | `1000000000` | 3H + 1 |

At phase 2 the high writes `10000000`. Nine following zeros bring
that record to the front. Phase 4 writes `001000000000`. Seven old
zeros and two new zeros expose its high at phase 6, which writes nothing.
The three lows are the only ones with more than six commands left.
During the final six commands shorter zero words may give further lows.
Empty visits are high. The rank matches the convention in
[Beacon](../beacon/README.md). The two constructions use different clock
encodings and have separate proofs.

## What the external reader does

For command k let (d,g) be (30,10), (20,8), (10,10) for phases 2,4,6,
and (1,0) elsewhere. The chosen moving rank is r = 3(k+d)+1.
Rank is a tap index, never a fixed coordinate. The sender tests a
single raw cell at physical site `q.tap r + t` at time t.

Set S = 2^96 and U = 2^(3d). Let n be queue length and b its first
bit (zero if empty). The launch age in clock periods is

```text
tail(n)  = 2^(3(d−g)+3n) mod (2U) for n>0, zero for n=0
low      = 4S+1 + U*(rotation(k)+b) + tail(n)
age(k,u) = 8^k * (low + S*body(u))
body(b::u) = 4+2b+8*body(u)             body([]) = 0
```

At rank r the whole body contributes full periods. The first bit adds
one quarter-turn. The tail marker adds a separate quarter-turn when
n = g > 0, and contributes zero when n > g. Two input-independent
reference samples choose a rotation producing the high, high, low
sequence for zero, one or two quarter-turns. Thus for n ≥ g > 0
only the combination of a high head and a correctly placed tail lowers
the tap. For shorter words the quarter-turn analysis need not apply.
Six forced zeros following each high, together with the invariant
that k+n is divisible by four before exhaustion, exclude such a short
alias on any live continuation beyond six more commands.

The row starts at age(0,input). Physical time is elapsed age times
the clock period. The reader tracks k and n, compares two actual taps
against calibrated references to recover the first two bits, reads
the corresponding appendant from the raw header, and computes the
next delay. The surviving queue cancels from that calculation. A finite
band also recovers the entire queue and address at each canonical
visit. Neither the calibration nor the subsequent delay needs H.
The reference calculations and physical times can be extremely large.

## Two different quantifiers

* [`fixed`](../../../Rule30/TrackSingletonResult.lean) uses Twin's fixed interpreter.
  For each two-counter input the construction specifies one sender,
  finite on blank tails, with no selected k. The source halts iff some
  canonical moving visit on that row gives a low.
  [`earliest` and `triple`](../../../Rule30/TrackSingletonRoute.lean) place the
  first low and the three guaranteed samples. This makes no claim about
  arbitrary intervening ticks or a stationary alarm on that row.
* [`family`](../../../Rule30/TrackSingletonResult.lean) fixes an arbitrary receiver
  distance parameter. The source halts iff **some choice of k** yields
  a mounted row with five consecutive zeros at fixed site 73. The
  [receiver](../../watch_head_canal/welcome/README.md) watches every tick. A low
  regenerates a westbound packet that reaches site zero, while a high
  leaves the station quiet forever. Each installation has the same
  periodic west tail and blank east tail.
  [`retained` and `every`](../../../Rule30/TrackSingletonPort.lean) prove that every
  mounted row still supports the complete external command reader,
  using calibrated taps of that installation even beyond the cut.
  Its adapter needs the chosen command time and rank in advance.
  This theorem does not put every appointment on one mounted row.

The missing step is an automatic admission mechanism on a single
physical row, with exclusion of all off-visit activity. Universality
with an intrinsic halt detector remains open.

## Reproduce

```sh
lake build Rule30.TrackSingletonResult
make orbit_fast
python -m research track_singleton
python -m unittest discover -s tests -p test_track_singleton.py
```

For P = `00100` and input `00000`, the raw eight-rule replay gives
H = 200 and lows at 170, 180 and 190, rank 601. The script checks the
four possible quarter classes symbolically and labels the unresolved
short residues 194, 196 and 198. It also runs an independent literal
Rule 30 contact at rank four with a two-cell clock and the same
quarter-turn logic. Its four selected trials give three silent controls
and one alarm at site 73 completing at tick 6846, then a regenerated
pair at 6872 and a site-zero alarm at 7098. The small physical trial
does not simulate the astronomical rank-601 row.
