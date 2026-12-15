# A first mark after arbitrarily many generated passes

`Rule30.ForwardLoomDepthHistory` imports the proof. The namespace is
`Rule30.SparseTag.Depth`. The source is the fourteen-slot sparse
cyclic tag program, with a mark on a true head at phase 3.
Take any two nonnegative integers m, n and any bit b. The raw
input consists of the frames

    U^m (E if b else D) U^n E.

Each frame has one high slot, at 7, 10, or 1 for U, E, or D
respectively. Use zero-based indexing. The input has length
N = 14(m+n+2) bits. The exact marked language on these inputs is

    m ≠ n or b = 1.

The detector is the same 65-site physical word as in
[Balance](FORWARD_LOOM_BALANCE.md), at absolute sites −64…0, tested
at every ordinary Rule 30 tick. `detects` proves all-time
equivalence with reaching the source mark. `nonregular` proves
that the language recognized by this compiled detector is
nonregular. `initialized` supplies the positive-duration simulation.
`observer` compares the detector with the external Queue reader.

## What changes at the contact

On a tie, put d = v₂(m+1) and c = (m+1)/2^d − 1. Both generated
arms have odd length until they have been halved d times. Every
halving pass is free of marks. A full pass with arms 2r+1 leaves
arms r, preserving the internal D or E. For each k from 0 through d,
`physical` gives the actual full Queue parse on the same orbit
when both arms have length h = (m+1)/2^k − 1. It is at source
command N + 28(m−h).

The even prefix of c U tokens now consumes 7c commands and
appends c/2 copies of U. The next generated separating token
exposes its distinguishing bit after three more commands. For
b = 1 the first marked command index and full tape are

    i = N + 28(m−c) + 7c + 3
    payload = 1000 U^c E U^(c/2)

where U = 1000000 and E = 0001000 on the generated tape.
`firstMark`, `current` and `onTime` place the contact at that
launch. With b = 0 the same physical sample falls strictly inside
the active generated D command at i−2. Its head is also one,
at phase 1. No command address permits a complete parse at the
sample. This row continues forever without a mark.
See `interval`, `parse` and `perpetual`.

Taking m = n = 2^d − 1 realizes any number d of full generated
passes before the contact. For m = n = 7 there are three such
passes after the raw sweep. The actual first mark is command 423
on the E branch. This is an unbounded family of finite placements.
Each installation selects one contact.

## Length-only placement

All placement constants use the reference r = ceil(N/28) − 1.
For the reference pair (r,r), use its own length 28(r+1) and
the formulas above for i and payload. Let L(j,w) be the Queue
launch rank of the literal bit string w at address j.

    z = L(3i, payload) − L(0, raw(r,r,1))
    t = 2^28 z
    Δ = 2147483632 · 2^(42r)

A common reference phase separates entries spaced by Δ on the
tap at 3i+1. Its existence follows by a finite scan of adjacent
strobes and the exact power-of-two toggle law. The phase, polarity,
time and address use N alone. When m ≠ n, no complete parse
occurs at this strobe. The physical test succeeds for either
value at the pin.

The script ignores the last constant E. It reads only slot 7
of each earlier frame and prefixes one U. Thus its translated
record is U^(m+1) D U^n regardless of b. It has signed value m−n.
Placement uses no count of either arm, sign, rank, or comparison
result. The physical prefix timings and bits obey the accumulator
law of [Record](FORWARD_LOOM_RECORD.md). `history` applies this
to every prefix. Each row also contains the complete raw Queue.
The western inverse may depend on its earlier boundary pairs.
Consequently the initial rows need not agree below the tap.

Let B be the maximum of t and `Duel.budget N`, and let p be the
polarity correction dash count, zero or one. Write

    R = 2B + 4(N/14) + 1
    G = N/14 + p
    K = 2(N/14) + B
    S = 1165 + 24732R + 288G
    T = 1085 + 80163R + 954G + 4203K.

The physical cell at absolute site S and ordinary tick t is the
moving raw tap from ray S−t. On a tie there is exactly one report
at t+T+1224 if b = 1 and permanent silence if b = 0.

## Three one-cell diagnostics

* At t−1, inspect the current cell at S. If it is one, flip only
  S−1. Otherwise flip only S+1. The next pin is reversed with
  every cell below it unchanged. `neighborEffect` and
  `neighborOnly` certify the result from the earlier tick.
* At t, flip only S. This exchanges eventual outcomes on ties.
  It leaves the off-tie outcomes positive. On the true tie it
  also erases every high-head parse at the contact. See `single`,
  `intervention` and `diagnostic`.
* At t+T+612 on a tie, the bit at absolute site 612 is b.
  Flipping only it exchanges the outcomes. The only possible
  later report is exactly 612 ticks afterward. See `edge`
  and `exchangeTime`.

These are separate counterfactual tests. The detector itself
runs with no interventions. The age of the selected launch is
built into the placement. The theorem does not provide a
receiver that chooses a new launch after every miss.

`forward_loom_depth.py` computes the schedule symbolically.
The tests check the strobe against independent source runs,
including seven full generated passes, and compare off-tie
outcomes for either sampled bit. Full orbit dimensions are too
large for direct replay. The physical theorems are proved in Lean.
The family remains decidable and universality is open.
