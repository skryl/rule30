# One physical cell per input on the eight-rule Latch

Give the machine any finite vector of bits. Set bit i at site
**238 + 548i**, counting from zero. At fixed length every other
cell in the entire initial row is unchanged. [Lean checks the exact
difference set](../../../Rule30/TrackChimePulse137Support.lean), including the
periodic tails and the literal eight-rule program.

On this family the following three statements are equivalent.

* At least one input bit is set.
* The fixed Latch reaches its terminal cycle.
* At site zero, some twelve successive ticks match `10?????????0`.

This replaces the [sixteen changes per input](../fuse/README.md)
with one. It uses a different fixed payload and a longer blank region.
The physical alarm still **predicts** the answer from the initial
contacts. [Its first completion precedes every moving command
read](../../../Rule30/TrackChimePulse137Alarm.lean). Sending an unknown-time
halt from a general program back to the receiver remains open.

## A sufficient termination test for arbitrary words

Use the [Latch](../../double_relay_bobbin_track/latch/README.md) payload of 68
zeros, a one, then 68 zeros. In **either phase**, any nonempty word
whose ones all avoid multiples of 137 reaches phase zero with the
single digit zero. [Extinction](../../../Rule30/TrackChimePulse137Extinct.lean)
proves this for unrestricted words, independently of the contact
construction.

In phase zero a sweep keeps the even positions. In phase one it emits
one zero per even position and the full payload for each odd-position
one. Each selected one leaves exactly one successor. For a survivor
at position x, with r earlier survivors and phase p in {0,1}, its
new position y satisfies

```
2y = x + p(137 + 274r).
```

Consequently, the [forbidden lane](../../../Rule30/TrackChimePulse137Follow.lean)
stays empty. It takes more to prove that all other pulses disappear.

Suppose the number of ones stops dropping at a positive m. Write W
for the width, x for the leftmost one, and D = W − 2mx. Because every
one survives, 2x′ = x + 137p. The next width satisfies
2W′ = W + (W mod 2) + 274mp. Subtraction gives

```
2D′ = D + (W mod 2).
```

This [contraction](../../../Rule30/TrackChimePulse137Drift.lean) eventually
leaves D = 0 or D = 1. At zero the width stays even and the phase
is fixed. Then |x − 137p| halves each step and cannot reach zero,
since x avoids multiples of 137. At one the width stays odd and the
phase alternates. Now |3x − 274| in phase zero and |3x − 137| in phase
one halve on alternate steps. Neither can vanish at an integer x.
The proof uses the population, |D| and this last distance in
lexicographic order. Once no one remains, the zeros converge.

## How one input cell affects both computations

The literal header `1001` starts at site 24. Each block is 548 cells of
the [steering background](../../quick_library/steer/README.md), starting at
28 + 548i, with one independently writable site at offset 210.
A 144-cell guard and the [remaining digits](../../../Rule30/TrackChimePulse137Layout.lean)
depend on length alone. With n inputs choose the least power of two R
strictly above 9864n + 3190, and put s = (n + 5 − (R mod 3)) mod 3.
The guard contains 109 cells of background, the 32-cell escape
marker and three zeros. For the rest concatenate

* s copies of `0010`,
* 274R − 2982 − 9864n − 138s copies of `0000`,
* one `0010`,
* 273R − 70 copies of `0000` and one final zero.

The fixed table and its final one follow this word. Both exterior
periods are fixed. The first raised pin at Q launches a [westbound
marker at Q − 1 on tick four](../../../Rule30/TrackChimePulse137Place.lean).
The guard on the all-zero run keeps site zero exactly 137-periodic.
The first active position can be arbitrarily far away, with
[identical earlier local history](../../../Rule30/TrackChimePulse137Wait.lean).

Two logical sweeps select every fourth digit starting at offset two,
so each pin counts. Every selected high adds 137 to the width. After
these sweeps the width is 547R + 137k for k active pins. The [unique
one in lane zero](../../../Rule30/TrackChimePulse137Stop.lean) is at
274R + 137k. For k positive, 137k is smaller than R. While the
displacement is even, the width, position and displacement all halve.
Once the displacement is odd, phase zero drops the sentinel. The
termination theorem applies immediately.

For k zero, halving by the factor R clears all other ones. From
width 547 and position 274 one more sweep reaches [a phase-one fixed
point](../../../Rule30/TrackChimePulse137Live.lean) of width 274 with the
only high at position 137.

## Reproduce

```sh
lake build Rule30.TrackChimePulse137Wait
make orbit_fast
python -m research track_chime_pulse137
python -m unittest discover -s tests -p test_track_chime_pulse137.py
```

Four pins use 143,223,981 literal input digits. The simulator stores
the long runs of zeros by length and follows the exact positions of
all ones for logical sweeps. For Rule 30 it materializes every cell
in the initial light cones of the requested samples and checks the
whole stationary trace through the proved deadline. The tests cover
all sixteen subsets. First completion for `1000`, `0100`, `0010` and
`0001` occurs at ticks 811, 2682, 4533 and 6422 respectively.
