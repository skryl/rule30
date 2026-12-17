# One return speed and one phase for every eight-rule input

**Every command now has a strictly later and farther east physical
sample.** On the [nonerasing eight-rule interpreter](../triplet/README.md)
one fixed-speed return to the west would preserve the order of the
signals and their halt code, for every program, input and running time.
No input-dependent phase adjustment is needed at the receiver.

[Lean proves the timing](../../../Rule30/TrackUniformTransport.lean) and
[the conditional stationary alarm](../../../Rule30/TrackUniformReceiver.lean).
The source samples are physical. **Their selection and delivery remain
external.** We have no construction that sends these arrivals to the
receiver on the same orbit. Rule 30 universality remains open.

## Installation

Write w for the finite binary input to Latch before X encoding and P
for the fixed payload. The initial row on zero backgrounds is

    10 | zero padding | 1 | w | eight-rule header | 1

Choose the padding length in 0 through 11 to make the length of the
padding, delimiter and w together congruent to 11 modulo 12. This
makes the extra factor in the panel period exactly 1 modulo 35.
It preserves the [distinct-orbit guarantee](../origin/README.md), even
under arbitrary spatial and temporal shifts.

The [observer](../../../Rule30/TrackUniformWalker.lean) starts from the literal
input and updates its next date using the head bit from the current
sample. As in Walker, the observer still carries unbounded elapsed time
and extent. It delays each sample by 35 whole periods of its tap. This
reads the identical bit at a new position, without changing its clock
phase. The dates are now far enough apart to [order the positions](../../../Rule30/TrackUniformSite.lean)
regardless of the unknown internal tap offsets.

## Source and target

At command i, let S be the padded panel period, r the current queue
and F = S · 8^i. The exact tick t and bounds on the source site x are

    t = 1 + F · (Queue.body(r) + 144)
    t − 4F < x < t

The [beam proof](../../../Rule30/TrackUniformBeam.lean) also finds a clear
region of at least 3i + 3 cells immediately to the east of the sample.
For 4n + 8 ≤ 3i + 3 a real 0110 packet train of length n + 1,
in one of two orientations, starts there iff the bit is high. Flipping
the sampled bit reverses that verdict. These trains move **east**.

For the proposed westbound path use a full receiver cycle
C = 35 · 2²¹ = 73,400,320 ticks. Advance one cell west every C ticks,
then add a fixed delay C − 1 at site zero. Additional whole cycles
of delay are harmless if applied uniformly.

    arrival = t + C · x + C − 1

At each common position on two proposed paths the later arrival
comes more than C ticks after the earlier one. The formulas exclude
collisions in this timing model. All arrivals land on a 2²¹-tick
boundary. Their residues modulo 35 equal those at the original
adjusted Walker dates. The input-dependent correction is already
included by running the literal seed from time zero.

Now take just the high arrivals. The [Trio receiver](../../track_chime/trio/README.md)
tests for consecutive phases 26, 23, 26. If the physical contacts
supply this stream when requested, an all-time detector at site −884
reports exactly for halting two-counter inputs and repeats forever
after the first latch. Finding a way to turn only the right eastbound
fronts into westbound traffic is the outstanding problem.

## Reproduction

```sh
lake build Rule30.TrackUniformBeam
make orbit_fast
python -m research track_uniform --word 00000
python -m research track_uniform --word 00100
python -m unittest discover -s tests -p test_track_uniform.py
```

The example runs the raw finite input through 1,024 ticks with the
fast Rule 30 runner. Even on this small input the first selected
date has 992 binary digits. For those dates the example uses exact
external integer arithmetic and rigorous position bounds. The first example reports at commands 220, 260 and 300. The
second has no report in the tested interval.
