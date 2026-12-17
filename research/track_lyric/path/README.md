# Predetermined paths on an ordinary Rule 30 orbit

A local test reads a fixed stencil at an address supplied by the time
alone. The simplest useful example is [one cell per tick](../watch/README.md)
on an arbitrary-length FIFO, with the path jumping between the blank
front and a physical pin. Here we ask what carries over to the fixed
universal eight-rule installation. A [single-register reader](../west/README.md)
now handles both universal empty-tape compilers. The sole mutable
register uses O(log log(t+4)) bits and selects which raw readings
count. Two obstructions constrain more local observations.

The [Copper Lyre detectors](../chase/README.md) give a positive
result on a different eight-rule board, including proofs for a
seven-site photograph and a bounded one-cell path. The [010 Latch
installation](../interval/README.md) uses a single-cell path and
two stationary alternatives after a literal pass of the original tape.

## Single-bit tests along ordinary slopes

A right-moving ray has positions j+t. Suppose that, however late we
start listening, the path crosses every ray with sufficiently negative
j. [Rays.unsound](../../../Rule30/TrackLyricRays.lean) proves that either raw
bit value used as an alarm gives a false positive on a looping CM2
instance. This holds after any fixed startup delay. The bad instance
can depend on the delay.

[Rays.noLine](../../../Rule30/TrackLyricSlope.lean) covers every line

```
x(t) = floor((a t + d) / b) + c,    0 ≤ a < b
```

for natural d and integer c. It includes a stationary sample, and more
generally the proof covers every nondecreasing path falling arbitrarily
far behind t. Its ray index x(t)−t decreases by at most one per tick,
so it cannot skip the entire set of rays carrying disagreements.
This result concerns a single bit. A multi-cell word or comparison
of many readings can still be silent while the bit itself changes.

For the proof, choose two looping example-3 inputs with the same
initial segment of the compiled tape, as long as needed. Their physical
rows have identical eastern tails yet different western edges, since
the age of the second can be arbitrarily large. At the rightmost
disagreement, Rule 30 propagates the difference east at speed one.
The path crosses that ray. Hence one loop reads a zero and the other
a one. [Rays.recovers](../../../Rule30/TrackLyricRays.lean) gives the stronger
statement that the entire sampled history, together with the known
eastern tail, determines the original row. If every sufficiently deep
ray is revisited arbitrarily late, one fixed looping input yields
arbitrarily late false reports by [Rays.repeats](../../../Rule30/TrackLyricSlope.lean).

## Local patterns near the right front

The [eight-rule fixed latch](../../../Rule30/DoubleRelayBobbinTrackLatchFixed.lean)
uses the ordinary [Queue encoding](../../compass_queue/overview/README.md) with blank tails.
Take a local pattern of any fixed width and height and look for it
at every tick, rooted at the moving position

```
x(t) = t − floor(log₂ t)
```

Here log₂ 0 is defined to be 0. [Epoch.logPath](../../../Rule30/TrackLyricPathCM.lean)
proves that **even one occurrence cannot characterize CM2 termination**
on this installation. For any such detector there are two inputs to
the same three-instruction program on which the alarm answers agree
and the computational answers differ. This is an obstruction for the
actual compiler on an unedited Rule 30 orbit.

## Which paths and observations are covered

Let n be the epoch number, equal to floor(log₂ t). More generally use
x(t) = t − f(n), with f a fixed integer-valued function. The proof
works when

```
3 floor((n−1)/2) − f(n)  →  +∞.
```

This includes every f(n) = floor(a·n/q) + b for natural a and q with
2a < 3q and an arbitrary fixed integer b. On a machine with a
word-length instruction and ordinary word arithmetic these paths
use a constant number of operations. The theorem has no cost
assumption on f.

The fixed local test can inspect a rectangle anchored at x(t), with
arbitrary fixed offsets in space and time. In the [stronger
theorem](../../../Rule30/TrackLyricPathCM.lean) it may see n itself and apply
any predicate to the entire future wedge

```
run(row, t+d)[x(t) − w + d + j],   d,j ≥ 0
```

for any fixed margin w. This includes arbitrarily many physical
observations east of the anchor. A fixed vertical window fits by
enlarging w by its height. Every finite set of fixed relative site
and time offsets fits the same way. The test has no access to the
position of t *within* its epoch.

For a fixed multi-cell stencil, the theorem leaves open a lag
proportional to t, the boundary rate 3/2 and observers that retain
and compare arbitrary history. It also leaves other encodings open. In particular, the
[positive pulse receiver](../gap/README.md) has an active western
supply and a stationary detector.

## Three rays per two doublings

In the frame moving right at speed one, ray j updates by XOR with
the OR of rays j+1 and j+2. If the two driving rays have period p,
the driven bit repeats after 2p. The standard [Cascade](../../../Rule30/Cascade.lean)
bound spends one doubling per ray.

[Three.third](../../../Rule30/TrackLyricThree.lean) saves a doubling every
three rays. Assume the rays above the next three positions have
a common even period p. Let X, Y and Z be the next three rays,
in order from east to west.

1. X(t) XOR X(t+p) is constant. Therefore X repeats after 2p.
2. Y(t) XOR Y(t+2p) is constant. Call this bit D.
3. Put Q(t) = Z(t) XOR Z(t+2p). Its increment by XOR equals
   D AND NOT X(t). Consequently Q(t) XOR Q(t+p) has constant
   increment D AND (X(t) XOR X(t+p)).

This last signal either stays fixed or alternates. Even p makes
it repeat after p. Cancelling the common term gives
Z(t+4p) = Z(t). All three new rays therefore share period 4p.
Starting with the blank eastern half-line and period 2, the first
3m rays from the front have period dividing 2^(2m+1), from time 0.

## Why a camera misses the answer

All inputs to a fixed Queue program start at different ages of one
common orbit in the moving frame. For a given epoch n choose
m = floor((n−1)/2). The period above is at most 2^n, the length
of the epoch. Eventually the whole observed wedge lies inside the
periodic rays or farther east. Any clip from one input can be
matched on another input in the same epoch. Only its time inside
the epoch changes. [Epoch.slide](../../../Rule30/TrackLyricEpoch.lean)
constructs the matching tick explicitly.

Early epochs also matter for a one-time report. If two source tapes
share M initial bits, their [Queue ages](../../../Rule30/CompassQueueEncoding.lean)
differ by a multiple of 2^(3M) because the tape uses octal digits.
For large enough M this preserves every observation in every early
epoch at its original tick. [Epoch.finite](../../../Rule30/TrackLyricPath.lean)
combines the two arguments. The required M depends on the fixed
program, path and margin, independently of the test.

## Opposite answers on one CM2 program

Take [example 3](../../../Rule30/TwoCM.lean), the table
`[decX 4, incX, decX 0]`. It terminates from (pc,x,y) = (0,1,y)
and loops from (0,0,y) for every y. The [common-prefix
proof](../../../Rule30/TrackLyricBarrier.lean) supplies arbitrarily long
identical initial segments of their actual compiled tapes as y
increases. Choosing y large enough for M rules out the detector.

The initial agreement also explains a separate difficulty for
[the literal sender](../sender/README.md). At entry pc = 0 the
first interpreter register is U = 7^data · 11^x · 13^y, where data
is the fixed interpreter's number for the table. Its low bit is 1.
For r = 2^floor(log₂ U), the first r array records have the same
contents on a suitable looping input. The [midpoint
proof](../../../Rule30/TrackLyricMidpoint.lean) shows exactly where a
distinguishing letter appears. Write base for the fixed stride
of a framed record. Among the initial positions

```
13 + 16 · ((i+1) · base + 2812),    1 ≤ i ≤ r,
```

only i = r reads high on the literal tape. The first changed bank
is shifted by 624 or 780 letters. This is a static marker, with
no claim of automatic westward routing. On that literal layout,
if the heartbeat stop marker is sound on all example-3 loops,
its start time t must satisfy |u| ≤ t + 34,077,474 for the
compiled tape u of any entry-pc-zero instance. A fixed startup
delay alone cannot cover these input-dependent common prefixes.

## Clips following the path through an epoch boundary

Allow each row of a bounded clip to use its own position x(t+d), even
when floor(log₂(t+d)) changes within the clip. If f tends to infinity
and still obeys the slow-growth condition above, then [Epoch.noTrail](../../../Rule30/TrackLyricTrail.lean)
excludes testing CM2 termination by arbitrarily late occurrences of any
such fixed clip. The test may also know the epoch number. Between
boundaries, every sufficiently late clip reappears inside the first
half of the same epoch on the other input. A clip straddling a power
of two eventually sees only zeros. [Epoch.reset](../../../Rule30/TrackLyricCrossing.lean)
reduces its ticks to a bounded interval of historical ages around
installation. The viewed rays are then west of the finite support.
The result does not exclude a test using one exceptional early crossing
or unbounded memory between clips.

## Transport by replaying the actual past

[Echo.carries](../../../Rule30/TrackLyricEcho.lean) gives a positive use of the
same ray periods. Let the initial row be blank strictly to the right
of b. Fix a stationary source site i, a clip height h, a residue class
and a startup parameter w. At tick t compute

```
n = floor(log₂ t),   v = max(0,t − 2ⁿ)
x(t) = 2ⁿ + i    when n ≥ w, v ≤ n and v is in the residue class
       t + n + w otherwise.
```

The active reading is exactly the historical observation at site i,
tick v, at every sufficiently large epoch. This equality holds for
the whole h-row clip extending any distance east. The idle clip is
then blank. A qualifying clip at v reappears at physical tick 2ⁿ+v
for every n at least v, w and the bound

```
2 · (max(0,b−i+h) + max(0,b+h)) + 10.
```

This path needs a word-length instruction, a shift, arithmetic and a
fixed residue calculation. It jumps between rays. No queue computation
enters its address. The waiting time for a large historical date is
exponential. [Echo.recurring](../../../Rule30/TrackLyricEcho.lean) proves that
arbitrarily late hits correspond exactly to some historical hit for
any test rejecting the blank clip. If w meets the displayed bound,
[Echo.once](../../../Rule30/TrackLyricEcho.lean) also gives safety from tick
zero. Without a uniform eastern extent bound, early hits may be
unrelated. [EchoDrain](../../../Rule30/TrackLyricEchoDrain.lean) specializes
this to the single FIFO pin at site −8.

## Checks

```sh
lake build Rule30.TrackLyricSlope Rule30.TrackLyricEchoDrain
python -m unittest discover -s tests -p 'test_track_lyric*.py'
```

The two CM2 obstructions are unconditional. The short Python checks compare
the three-ray period with ordinary Rule 30 evolution and compare the
sets of moving suffixes in six small dyadic epochs.
