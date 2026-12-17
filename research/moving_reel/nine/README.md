# A reusable sender for arbitrary-order Track Nine timing words

For the restricted eight-rule [Nine family](../../flare/track_nine/README.md),
one stationary Rule 30 pin gives all three requested raw command bits
at every request. Every binary timing word of the admissible width works,
in its original order. The same pin exposes every timing bit. A second
station sees exactly one `0011` on a stopping run and none on a live run.
These claims cover the infinite future, including after exhaustion.

## What runs

Let `b` be the veto bit and `e` a timing word of length `J`. Choose
`U ≥ max(5, 4J)` with `9U+1` a power of two and put `m = U−J`.
The cyclic tag input comes from the [Nine layout](../../../Rule30/DoubleRelayBobbinTrackNineLayout.lean).
For the source register `w` of length `n = 4U+5`, `w[2]` is the veto
and `w[4+4i]` is the timing bit `e[i]`. The remaining even-indexed bits
have the prescribed Nine layout. Odd-indexed bits are free.

Set `d = 7U+1−J` and `I = d + number of ones in e`.
The following [correspondence](../../../Rule30/MovingReelNineLink.lean)
holds for every nonnegative request index `i`.

| Raw command index | Physical site | Tick |
|---|---|---|
| 40n − 30 + 64i | −17 | 88i |
| 40n − 20 + 64i | −17 | 88i + 1 |
| 40n − 10 + 64i | −17 | 88i + 2 |

These three bits equal `111` exactly when `b = 0` and `i = I`.
Every other requested triple is `000`. The four cells −2 through 1
can be monitored continuously from tick zero. On a stopping run
the only `0011` occurs at tick `88I+22`. The source first empties
at command `40n+64I`. The date formula is for verification. The
detector needs no scheduling information.

## How the duration is encoded

The installer concatenates one fixed [block](../../../Rule30/MovingReelNine.lean)
for each input bit, then appends `d−J` low blocks and one veto-dependent
report block. Each timing block starts with an eleven-tick gap.
Its value pulse takes eleven ticks for a low and 99 ticks for a high.
Six more gaps make the total duration 88 or 176 ticks.

At 16 ticks into each [block](../../../Rule30/MovingReelNineRun.lean), site −17
contains the original bit. The next such reading is 88 ticks away after
a zero or 176 after a one. The [cursor theorem](../../../Rule30/MovingReelNineRead.lean)
recovers the entire timing word in order using these measurements.
No sorting, population count or cyclic tag replay enters the encoder.
The inverse time columns include the different pulse lengths, so the
initial patch depends on the data beyond individual switch positions.
Both tails use a fixed period-143 background. A common support bound
for this width runs from `−17−2816(7U+2)` to `−17`.

## Repeated reports and causal checks

A positive [report](../../../Rule30/MovingReelNineProof.lean) begins with
`0xbb` at sites −24 through −17, low bit first. A 66-tick drive followed
by two gaps restores the receiver. An arbitrary finite sequence of
positive and negative [reports](../../../Rule30/MovingReelNineTrain.lean)
can run on one orbit. Each positive block gives exactly one alarm.
A negative block gives none. Three independent diagnostic runs flip
site −17 on the first, second or third positive sample. Each edit
prevents any alarm through the original alarm tick. Ordinary evolution
uses no edits.

The circuit implements this family's sparse raw observations and its
halting criterion. The veto decides termination in this family and the
timing word controls the delay. The variable durations are installed in
advance. A general queue still needs to generate a report from its own
runtime state.

## Replay

```sh
lake build Rule30.MovingReelNineRead
python3 -m research moving_reel_nine 0 1 --full --edits
python3 -m research moving_reel_nine 0 010011010 --extent 455 --edits
python3 -m research moving_reel_nine 1 010011010 --extent 455
python3 -m unittest discover -s tests -p test_moving_reel_nine.py
```

The replay builds the sampled light cones. `--full` installs the full
support bound. AVX-512 replay of the two width-1,825 examples checked
3,188 triples per run against independent literal cyclic tag execution.
The stopping example had its only observed alarm at tick 279,950 and
emptied at command 276,584. Its three diagnostic edits all suppressed
the report. The live example stayed quiet throughout the sampled range.
The [exact timing proof](../../../Rule30/MovingReelNinePlate.lean) establishes
the unbounded claims.
