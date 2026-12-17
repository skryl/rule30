# Fixed-site signals on the Ring

All inputs use the original [Ring encoding](../ring/README.md).
The observations below never intervene in the Rule 30 orbit.

* **A fixed site distinguishes the delayed marked and unmarked
  inputs at the first possible tick.** The receiver uses four states
  plus a fixed, input-independent list of observation dates and
  comparison bits.
* **On arbitrary inputs, a second comparison gives a sound partial
  report.** It detects a first one in phase two. It misses marks that
  depend on a later one.
* **Every absolute site sees every length-five temporal and spatial
  word on the silent empty input.** Checking any predicate of such
  a window on every tick cannot identify marks.
* **One bit of feedback also fails.** Any time-independent machine
  reading one fixed cell every tick, remembering one bit and
  remaining silent on the empty input can only emit on its first
  sample.

The clock and comparison bits for the positive test are external.
An exact, uncalibrated local signal for general Ring execution
remains open.

## Earliest distinction

At absolute site 15 the first two ticks are 00 for empty, 10 for a
zero head, and 01 for a one head. Write D(k) for the distance from
site 15 to the initial tap k. These are strictly increasing dates.

Given a prefix with n preceding symbols and final symbol b, compare
the actual site 15 with the same site on the ordinary Ring row for
just that prefix. The two observations determine the successor.

| Outcome | First different tick at site 15 |
| --- | --- |
| Another symbol, zero | D(4n+1) |
| Another symbol, one | D(4n+2) |
| End of input | No difference |

The proof in [Sensor](../../../Rule30/CompassRingSensor.lean) and
[Probe](../../../Rule30/CompassRingProbe.lean) uses the change from a terminal
digit to a digit with a successor. This adds 2 or subtracts 4. Every
deeper contribution is a multiple of 16. The common prefix scales
the difference by 16 to the power n. The resulting lowest changed
binary digit identifies the rightmost differing physical cell,
because the upper 13-phase clock is identical. This difference
travels right at exactly one cell per tick.

[Recover](../../../Rule30/CompassRingRecover.lean) proves that the complete
tape can be recovered from this column. The comparisons in this
general decoder depend on the already read prefix. The next test
uses only the fixed calibrations for strings of zeros.

## A four-state receiver with a fixed schedule

Consider the [delayed family](../ring_window/README.md) with 3d+2
zeros followed by b. Only b decides whether the pilot marks.
At each index n sample site 15 at D(4n+1). Compare this with the
same sample on n+1 zeros. Continue while they differ.

For b equal to one the first match has index 3d+1. For b equal to
zero its index is 3d+2. Keep the index modulo three and use one
absorbing state after a match. Emit precisely on a first match
at residue one. No length, d or launch times are supplied.
[Delayed](../../../Rule30/CompassRingDelayed.lean) proves the exact signal
and the first possible distinction. All sites from 15 rightward
agree on every earlier tick for the paired inputs.
[Meter](../../../Rule30/CompassRingMeter.lean) checks the four-state
implementation and its dependence on past samples only.

The fast receiver also emits on 00, a silent input outside this
family. To prevent false positives on arbitrary inputs, require
the zero head and compare at D(4n+2) with n+1 zeros when a fast
report is proposed. Announce only if this second comparison
differs. [Leading](../../../Rule30/CompassRingLeading.lean) proves that any
such report implies a genuine marked pilot instruction. This
test is complete on the delayed family. On 001 the first
distinction is tick 42 and the confirmed report is tick 44.
Both precede the original third launch at tick 4,704.

## Short uncalibrated tests

The proof uses only the empty Ring orbit. [Cover](../../../Rule30/CompassRingCover.lean)
packs 32 words at 2,048 sites per word and checks 512 start times.
[CoverRead](../../../Rule30/CompassRingCoverRead.lean) interprets each bit
as an actual measurement. [CoverTail](../../../Rule30/CompassRingCoverTail.lean)
extends the result to all integer sites. On the left an eight-tick
shift preserves every needed sample. On the right a period of
143 covers the required time. [CoverStop](../../../Rule30/CompassRingCoverStop.lean)
excludes fixed words of lengths one through five and arbitrary
predicates on the five samples, applied at every tick.

[Filter](../../../Rule30/CompassRingFilter.lean) allows arbitrary transitions
and emissions from either of two memory states and either input bit.
If a state emits upon reading a, a silent orbit must be in the other
state before every occurrence of a. The empty input contains aaa
and aba for either b. These observations force the other state to
be safe forever. Silence on the empty input then forces the initial
state to leave the emitting state on its first sample. The delayed
pairs can agree on that sample at any chosen fixed location, so no
such receiver is exact.

## Replay

```sh
lake build Rule30.CompassRingRecover Rule30.CompassRingFilter
python3 -m unittest discover -s tests -p 'test_compass_ring_sensor.py'
python3 -m research compass_ring_sensor --preparation direct
python3 -m research compass_ring_sensor --depth 1
```

The replay checks every lane in the finite coverage calculation
using ordinary Rule 30 evolution. For large input phases the default
comparison replay uses the proved period of the measured lower
suffix and the original period-13 upper clock. Direct preparation
uses the entire launch time on the needed moving strip. Full
preparation materializes the whole encoded patch and can be much
more expensive. The infinite conclusions use the Lean proofs.
