# A monotone one-cell reader for the original universal queue

[Needle.detects](../../../Rule30/PentaTollEastStrikeGridFifoCadenceDecode.lean)
gives a single prescribed trajectory on the **original**
[Cadence](../strike_grid_cadence/README.md) board. The initial
row contains the normal Latch.Fixed literal queue and its ordinary
seven-slot western receiver. It has fixed periodic backgrounds.
There is no extra register, timing field or command schedule in the
initial row.

The observer sees one bit at every tick, beginning at an arbitrary
unknown tick c. The path starts at site −28 and advances **0, 1 or
2 cells east per tick**. Its address uses only arithmetic and floor
logarithms of the tick. The same path and the same decision algorithm
work for every source program and starting configuration.

    (∃n, Needle.read (segment (Needle.recording p s) c n) = true)
        ↔ Halts (Two.step p) (Two.stopped p) s

Every positive answer certifies a genuine halt. On a halting machine,
all sufficiently long recordings starting at c receive a positive
answer. More generally, `Needle.spacetime` recovers the value of
**any specified raw spacetime cell**, including cells observed
before c, from a sufficiently long recording.

**Scope.** The observer is passive and may use unbounded time,
memory and arithmetic. The path sometimes outruns light speed by
one cell in a tick. Its ten-bit timing word occurs on both halting
and nonhalting machines. That word is a clock. The physical Plate
receiver on the same orbit still responds to its own accepted
pickups. `Needle.combined` states both results separately. The
autonomous delivery of an exact halt signal remains open.

All theorem names below are relative to
`Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader`.

## The trajectory

Set q = floor(log₂ t) with q = 0 at tick zero and set i = floor(q/2).
For i < 4 take W = 0. Otherwise let m = 2^(floor(log₂ i)−2) and
use this triangle.

| Range | W |
|---|---|
| 4m ≤ i ≤ 5m | i − 4m |
| 5m < i ≤ 7m | 6m − i |
| 7m < i < 8m | i − 8m |

The usual address is t − 28 + W. Add one exactly when q is odd,
q ≥ 8, W = 0 and 2 ≤ t − 2^q < 10.
[Wave](../../../Rule30/PentaTollEastStrikeGridFifoCadenceWave.lean) proves
that all relative rays are visited on arbitrarily late even blocks.
[Jumps](../../../Rule30/PentaTollEastStrikeGridFifoCadenceJumps.lean)
proves the step bound at every tick, including block transitions.

For any relative site j, time residue s, positive period p and cutoff,
[Visit](../../../Rule30/PentaTollEastStrikeGridFifoCadenceVisit.lean)
chooses a sufficiently late even block q whose relative site is j.
The following tick lies inside that block and exceeds the cutoff.

    T = s + p · (floor(2^q / p) + 1)

This works for general periods, including the non-dyadic periods used
in the reference comparison.

## Acquiring an unknown starting tick

The five-bit words 11011 and 00100 are absent from every straight
unit-speed eastward diagonal of every Rule 30 orbit. [Forbid](../../../Rule30/PentaTollEastStrikeGridFifoCadenceForbid.lean)
checks all 512 possible nine-bit initial cones in Lean. Hence an
occurrence of 1101100100 crosses a change of relative ray inside
each of its two five-bit halves. The only two changes close enough
are the outward and return steps on an odd block. Their separation
of eight ticks forces the start of the word to be exactly 2^q + 1.

[Needle](../../../Rule30/PentaTollEastStrikeGridFifoCadenceNeedle.lean)
proves that the original western stock at sites −28 through −1 is

    0111001101010010100100100010

The two first 19-cell control commands suffice to certify it. The
physical samples at ticks 1 through 10 on relative rays −28, then
−27 eight times, then −28 give 1101100100. The moving clock returns
this finite cone at every sufficiently large power of two. The word
therefore recurs arbitrarily late on every installation.

Let two occurrences in the recording start at offsets a < b.
Their absolute starts are 2^i + 1 and 2^j + 1, with i < j.
Consequently 2^(j−1) ≤ b−a < 2^j, and the recording starts at

    c = 2^(floor(log₂(b−a)) + 1) + 1 − b.

[Pulses](../../../Rule30/PentaTollEastStrikeGridFifoCadencePulses.lean)
needs no assumption that the two occurrences were consecutive.

## Recovering a finite tape bound

The original Cadence installation has two possible padding lengths
d = 2 and d = 6. For each one the first plain records coincide with
the corresponding infinite reference in
[Period](../../../Rule30/PentaTollEastStrikeGridFifoCadencePeriod.lean).
Each reference eventually repeats a nonconstant spatial word of
length L = 3,518,437,343,100,928, which is one modulo three.
These are fixed comparison controls independent of the user input.

[Ring](../../../Rule30/PentaTollEastStrikeGridFifoCadenceRing.lean)
proves that this periodic tail never becomes constant.
Four equal neighboring outputs of Rule 30 force equality of two
input bits three cells apart. A constant output tail would give a
predecessor of period three as well as period L, forcing period one.
The initial plain record contains a high immediately followed by a
low. Thus a high survives somewhere in each periodic row forever.

In the east-moving frame this finite ring eventually repeats in time.
Any finite input is blank far enough east. The visitation formula
therefore finds, after every cutoff, a reference high observed as a
low on the actual board. The comparison is made only on the periodic
part of each reference. The two sample times give a common upper
bound M on the initial plain-region border by causality.

[Scale](../../../Rule30/PentaTollEastStrikeGridFifoCadenceScale.lean)
bounds the initial tape length by (2M⁴ + 2)L + 4,194,304.
The program counter is bounded by the table numeral because every
encoded instruction increases that numeral. This matters when the
initial program counter shifts the interpreter register by an
arbitrarily large number of bits.

## Recovering the physical computation

The measured bound supplies an upper bound E on the exponent of
the moving period. On relative ray j every cell at time s repeats
at times s + p·v, where p = 2^(E + 9 + max(0,−j)).
[Archive](../../../Rule30/PentaTollEastStrikeGridFifoCadenceArchive.lean)
uses agreement of the full eastern half-line, which covers raw
cells at all times. [Sweep](../../../Rule30/PentaTollEastStrikeGridFifoCadenceSweep.lean)
reads those repetitions from the monotone trajectory.

[Unpack](../../../Rule30/PentaTollEastStrikeGridFifoCadenceUnpack.lean)
removes the observed right blank, terminal high, fixed table, two-bit
start and alignment padding. The recovered literal tape supplies the
clock settings. Subsequent measurements implement the
[moving reader](../strike_grid_path/README.md) on this same
orbit. It reconstructs the clock taps, calibration and two hands
from real readings. The exact phase-zero terminal test follows.
No answer is permitted until every requested bit is present.

[Monitor](../../../Rule30/PentaTollEastStrikeGridFifoCadenceMonitor.lean)
also gives a version under `Bare` on the earlier jumping path.
It uses the same original literal board. Its synchronization relies
on a finite western lookup table. The monotone trajectory above
uses no such address table.

## Replays

    python -m unittest tests.python.penta_toll_east.test_penta_toll_east_strike_grid_needle
    python -m research penta_toll_east_strike_grid_needle
    python -m research penta_toll_east_strike_grid_needle --verify-stock

The optional last command needs the inverse preload executables.
It independently regenerates the western stock. The small tests
cover all forbidden-word cones, the ten-bit witness, address changes,
both dyadic and non-dyadic appointments, omitted clock occurrences
and small nonconstant periodic tails. The full universal recording
is far too large to materialize. The all-input claim is the Lean
theorem.
