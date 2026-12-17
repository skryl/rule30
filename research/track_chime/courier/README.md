# A westbound bit at the triplet clock rate

The same five cells **0110b** admit and regenerate a payload b at each
hop. Every hop moves the bit one site west. The three tested data cells
are 1, 0, b, so the [triplet receiver](../trio/README.md) reads b
directly. Everything east of b is arbitrary.

One hop takes 64,360 + 187,560 n ordinary ticks. At n = 391 this is
**Q = 73,400,320 ticks**, exactly 35 triplet blocks. Distance costs no
change of phase. The individual contact number modulo two is preserved
as well.

Two constructions use this local transport.

* With a [single recurring western control](../../../Rule30/TrackChimeCourierLine.lean)
  the bit moves west forever. The same ultimately periodic western
  half-line works for both values and every number of hops.
* A [finite itinerary](../../../Rule30/TrackChimeCourierAlarm.lean) of any length
  k can terminate at a fixed stationary alarm. Initially b occupies
  x = 164 + k. Only this site differs between the two payloads.
  At tick Qk the physical contact at x = 160…164 is 0110b. A fixed
  rolling test on **x = −884** reports repeatedly for high and never
  for low, even when it starts scanning during transit.

These are one-bit results. The finite itinerary uses a western control
prepared for its length. The recurring supply and the terminating
supply are different. Neither result supplies the series of moving
Queue highs. In particular, simultaneous compatibility of the western
controls for multiple arrivals, an autonomous launch at each genuine
high, and a quiet idle response are open. The port theorem does not
claim the entire stationary triplet receiver is already present on
the same orbit.

## One hop

Start the header at zero. The [direct gate](../../../Rule30/TrackChimeGate.lean)
returns phase 10 for low and 4 for high at −160 after 482 ticks. A
modified Apex return moves 159 sites east in 18,454 ticks. Two ordinary
returns with 9 and 131 spins take another 45,424 ticks. The result is
phase 2 or 15 at −1. These two phases begin with 01100 and 01101.
Ten returns of 24 spins restore both labels, so any number of these
padding groups preserves the raw bit and the output location.

[Courier](../../../Rule30/TrackChimeCourier.lean) checks the five-cell port,
[Delay](../../../Rule30/TrackChimeCourierDelay.lean) composes the steps, and
[Port](../../../Rule30/TrackChimeCourierPort.lean) proves the arbitrary-date,
arbitrary-distance contact and its physical request line.

## A stationary alarm, including the trip to the station

The [terminating receiver](../../../Rule30/TrackChimeCourierSink.lean) starts
at tick A = Qk + 482 and repeats a return of 17,036 ticks. From high
it cycles through 4, 1, 5, 15. From low it cycles through 10, 13,
2, 14, 3. Its 16-sample phase-five test at −884 matches at
A + 36,181 + 68,144 n on the high run and nowhere after A on the low run.

To exclude earlier false starts, add a [four-sample guard](../../../Rule30/TrackChimeCourierDrift.lean).
Write C(t) for the bit at −884. Far enough from arrival, a shift of Q
ticks moves a western region one site left, giving the identity

    C(t+Q+1) = C(t) XOR (C(t+Q) OR C(t+2Q)).

Require the four values at offsets 0, Q, Q+1, 2Q to be **0100**.
They violate the identity. Therefore a candidate can occur only
sufficiently near the landing or after it. Test the 16-sample word
at offset **5,387,607,416,571,457** from that candidate. This large
fixed offset exceeds the proved uncertainty and aligns the second
test. It is independent of k. A high guarantees successful starts at
A + 116 + 68,144 n. The theorem allows other starts on a high run.
A low excludes every possible start. The detector uses just 20
samples but spans a very long interval.

## Reproduction

```sh
lake build Rule30.TrackChimeCourierAlarm
make orbit_fast preload_fast
python -m research track_chime_courier --hops 2
TRACK_CHIME_COURIER_FULL=1 python -m unittest discover -s tests -p test_track_chime_courier.py
```

The raw replay checks the shorter unpadded or lightly padded variant,
including every intermediate label, the restored payload and the first
two 16-sample test windows at the station. The tests check the 391-pad
timing and label recurrence separately. The full synchronized distance
and the all-time guard are verified symbolically in Lean.
