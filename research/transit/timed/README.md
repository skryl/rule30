# Serial tests for the Queue and Ring clocks

On the existing [Queue](../../compass_queue/overview/README.md) and [Ring](../../compass/ring/README.md)
carriers an append can find the end **without popping any surviving
symbol**. The observer uses two sequential measurements. It follows one
moving cell for a run of ones. When a run qualifies, it waits to sample
one other cell. A one there confirms the end. This works for every
finite surviving tape, including the empty tape.

The test keeps all original launch times, physical program signals and
input encodings. It does not measure the width of the patch or retain
a band of a previous row. The observing clock is external. It still
tracks elapsed time, follows rays and uses the calibrated tap locations
of the board. The marked signals are valid only at recognized launches.
This leaves the autonomous alarm problem open.

## Pop

A ray r denotes ordinary site r+t after t ticks. One strobe is P ticks,
where P is 32 for Ring and the existing header clock for Queue.

Follow the [two-cell scan](../../watch_head/contact/README.md) left from the source
at −2. Its first departure from 01 identifies the address i of the
contacted tap. Set S = 2ⁱ. The contact occurs before S strobes.

* For Queue read tap i+1 at S strobes. A zero ends the pop on a one
  head. Otherwise read tap i+2 at 3S strobes. A one there means the
  tape was empty, a zero means a zero head.
* For Ring the existing empty and head lines are already available.
  For head one start at S strobes, for head zero at 3S. Read tap i+1.
  A zero ends the pop. Otherwise wait 2S more and read tap i+2. A
  zero ends the pop, a one asks for another 4S with no more tests.
  At the first sample the coefficient of S modulo 16 is 10 for a
  following one, 14 for no successor and 0 for a following zero.

## Append

Start elapsed time again at the pop. Skip this stage for an empty
appendant. Use the physical program selection for a nonempty v.
The constants below use the respective encodings B of Queue and Ring.

| Layout | Count C | Window coefficient a | Deadline at scale S |
| --- | --- | --- | --- |
| Queue | Twice the observed entry | 2 + 8 floor((C−4)/8) | C S |
| Ring, empty survivor | 8(B(v)−12) | 38 + 52 floor((C−320)/416) | C S / 8 |
| Ring, nonempty survivor | (B(0 :: v)−202)/2 | Same as above | C S / 8 |

Ring ray 2 at the pop selects the count. For Queue try S = 1,8,64,…
and for Ring S = 1,16,256,… . Each trial has S = 2ⁱ. Its deadline
precedes the start of the next trial. The trial schedule does not
depend on the contents or length of the surviving tape.

Try a start at each strobe d in [(a−1)S,aS). Queue uses only the first
half of that interval. Write D for the distance from −2 to tap i+1.

1. Starting at d, require a one on tap i+1 for 1 + floor((D−1)/2)
   consecutive **ordinary ticks**. Every start in this window uses the
   same ray. A zero rejects all pending starts.
2. At most one start can qualify. Its run ends before d+2S strobes.
   At d+2S read tap i+2 on Queue or ray 2 on Ring. If this bit is one,
   return at the deadline for this trial. Otherwise try the next scale.

For a run of h+1 ones on any ray, the 2h sites immediately to its right
at the start must all have been zero. This follows by applying Rule 30
at the ray and then at its second neighbor repeatedly. Conversely that
blank interval suffices for the ray to retain its one. The cell just
below the source is already zero at every strobe. Together these facts
give exactly the clear band and contact at i+1. The next tick after a
qualifying run is zero.

## Why the timing isolates the end

Let s be the launch index of the survivor, H = floor((s−1)/S). If a
run qualifies, s+d is an odd multiple of 2S. The window has length S,
so its only possible value is (H+a)S. This proves uniqueness of the
start and fixes the coefficient sampled 2S later.

On Queue, a is 2 modulo 8. The run and second bit together require H
to be 0 modulo 8. Below the tape end every group of three consecutive
bits of s−1 contains a one. At and above the end H vanishes. The
first-half condition now reduces to 2s>S, true exactly at the end
among these scales.

On Ring, a is 38 modulo 52. A run rules out scales below the head,
where H is odd. The second bit is one exactly when H is 12 modulo 13.
From the head through the end H is the body of the remaining suffix.
Only the empty suffix has this residue. Above the end H is zero.

The Lean proof gives the exact launch equivalences for every marked
Queue target and every three-entry Ring target. See
[Ray](../../../Rule30/TransitTimedRay.lean),
[Window](../../../Rule30/TransitTimedWindow.lean),
[Digits](../../../Rule30/TransitTimedDigits.lean),
[Binary](../../../Rule30/TransitTimedBinary.lean),
[Hex](../../../Rule30/TransitTimedHex.lean),
[Pop](../../../Rule30/TransitTimedPop.lean),
[Queue](../../../Rule30/TransitTimedQueue.lean) and
[Ring](../../../Rule30/TransitTimedRing.lean). The final statements are
`Timed.Binary.correct`, `Timed.Hex.correct` and `Timed.Hex.pilot` in
`Rule30.Rotor.Front.Pair.Compass`.

## Replay

    lake build Rule30.TransitTimedRing
    make orbit_fast
    python3 -m research transit_timed queue --word 10
    python3 -m research transit_timed ring --word 10
    python3 -m research transit_timed queue --rules 1,0 --word 1 --steps 4
    python3 -m unittest discover -s tests -p 'test_transit_timed.py'

The first two examples append a zero after removing the leading one.
All times below are ordinary ticks from the initial launch. The Queue
example rejects a complete run at the wrong scale using the second bit.

| Layout | Pop | Accepted run starts | Second bit | Return |
| --- | ---: | ---: | ---: | ---: |
| Queue | 256 | 22,784 | 55,552 | 65,792 |
| Ring | 32 | 1,157,664 | 1,174,048 | 1,557,536 |

The replay materializes the complete finite input patches, forbids
lookback and checks every raw observation against independent light
cones. Both examples passed with AVX-512. The finite event bound in
the examples is separate from the proofs.
