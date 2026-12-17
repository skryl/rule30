# Siren retries after physical packet loss

The stationary Apex [Siren](../siren/README.md) can lose any subset of
the four-cell flags it has already generated. A detector at one fixed site
recognizes exactly its intact deliveries. The physical return still carries
the source head and appendant even after a loss. The same initial row works
for every schedule of faults.

## One visit

All coordinates below are fixed laboratory coordinates. Visit `n` starts
at `17380 n`. Times in this table are offsets from that start.

| Time | Sites | Observation |
| ---: | --- | --- |
| 2066, before intervention | −877 through −874 | The ordinary Rule 30 step produces `0110` for a flag, `0000` otherwise. |
| 2066, after intervention | −876 | An optional clear changes `0110` to `0010`. A clear on `0000` does nothing. |
| 2109 through 2115 | −884 | Only an intact flag gives the seven-bit prefix `0111001` here. |
| 2162 | carrier lane | The damaged wave has recovered the canonical phase-five lane entry. |
| 5394 | −884 | The last probe for this candidate completes the test. |
| 16992 | 165 through 202 | All 38 bits of the received message agree with the intact orbit. |
| 17380 | controller | The state and complete western continuation are ready for the next visit. |

The loss is a genuine external fault at the packet. It occurs 49 ticks
before the decisive sample, eight sites away. The station is never edited.
No quiet command replaces a transmission. The sender runs without an
acknowledgement and is independent of which packets the receiver hears.

The short stationary test checks the seven-bit prefix and nine more high
samples at offsets 88, 488, 889, 1290, 1687, 2086, 2487, 2888 and 3285.
The dense version checks all 3286 samples. Both slide over every tick and
use only site −884. The seven-bit prefix alone is insufficient outside
the controlled part of a visit. The extra probes rule out boundary
matches by hitting a guaranteed blank interval in the next visit.

## Exact delivery guarantee

`Rule30.TagRelay.Apex.Siren.Drop.complete` provides one periodic-exterior
encoding for the four source inputs. It quantifies the fault set after the
encoding. At every visit the emitted packet, the change at exactly one cell
when a genuine flag is hit, and the downstream head and appendant are
related to the actual four compiled source pops. For every time `t` the
test succeeds exactly when there is some visit `n` with

- `t = 17380 n + 2109`,
- the compiled source after `4 n` pops begins with `0110`,
- that packet escapes the fault.

For input `1`, the first generated `10` supplies the marked head. Flags
are sent on visits 3, 4, 5 and all later visits. Losing the first `m`
flags gives earliest detector start `17380 (3+m) + 2109` if the next
one gets through. Arbitrarily many losses between intact deliveries are
allowed. If every flag is struck, the intact-packet detector stays silent.
Input `10` remains live and ordinary forever. It, `0` and the empty
input give no reports under any pattern of attempted clears.

The source flag train grows without bound. The physical controller stores
a finite quotient identifying all nonempty pure flag trains and preserves
their heads and emitted words. No length readout, general cyclic-tag queue
simulation, autonomous fault generator or universality claim follows.

## Verification

- [LossCheck](../../../Rule30/TagRelayApexLossCheck.lean) verifies a 1404-tick
  transition to the packet, then a fresh 96-tick disturbed certificate
  and every sample of the transient.
- [LossLane](../../../Rule30/TagRelayApexLossLane.lean), [Loss](../../../Rule30/TagRelayApexLoss.lean)
  and [LossReceiver](../../../Rule30/TagRelayApexLossReceiver.lean) preserve the two
  western contact wires and recover a message for every aligned receiver
  handling delay zero. The result permits arbitrary continuation data.
- [SirenDrop](../../../Rule30/TagRelayApexSirenDrop.lean) defines a single trajectory
  with genuine Rule 30 steps between optional clears and proves the
  return at every visit. The clean trajectory is the ordinary orbit.
- [SirenRetry](../../../Rule30/TagRelayApexSirenRetry.lean) proves exact all-time
  detection, rejection, finite bursts and recurring delivery.
- [SirenDelivery](../../../Rule30/TagRelayApexSirenDelivery.lean) proves recovery of
  the full message, the compiled source transition and the encoding theorem.

```sh
lake build Rule30.TagRelayApexSirenDelivery
python3 -m research tag_relay_apex_siren_retry 1 --steps 6 --faults 0 1 2 3 4
python3 -m research tag_relay_apex_siren_retry 10 --steps 4 --faults 0 1 2 3
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_siren_retry.py'
```

The replay runs a single packed light cone, samples the column through
the end of every test starting in the requested visits, and checks a
whole remaining command plus a nonempty future at the last return. Source
comparison is performed after the evolution. The first example has three
ineffective clears, two genuine losses, and exactly one intact report
starting at tick 89009. The second has none.
