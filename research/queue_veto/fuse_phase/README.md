# A FuseLine contact using the inherited eastern pattern

The [blank guard](../fuse_boundary/README.md) fails beyond a finite
command rank. A different receiver uses the actual eastern bits of
sufficiently deep taps. On a correctly phased echo of a genuine command,
**an intact western half alone determines the entire contact**, including
the head bit and all eleven eastern guard cells. The station can remain
at site zero throughout.

**Correction.** [Reverse evolution](../fuse_reverse/README.md) proves
that the full deep-contact predicate on compiled inputs is impossible.
The local eleven-cell gate and its timing results remain valid. The
compiled corollaries have an unsatisfiable hypothesis.

## Clock and medium

For a command of rank j at elapsed strobe n, take echo number k starting
with k = 0. Let P be the stride, E the initial age, r the moving
coordinate of tap j+1, and A the start of the initial patch. Define

    T = P · (n + 2^j · (1 + 4k))
    s = r + T

The [alignment condition](../../../Rule30/QueueVetoFuseTrackPhaseAlign.lean) is
`40 · (P E + T) ≡ 39 mod 143`. Every power-of-two stride admits a
solution among k = 0 through 142. This arithmetic statement does not
supply the western half.

Assume that r + 11 < A − 31 P E, and that the Flare medium extends
through site s−1 at tick T with phase 124 at s. The
[return computation](../../../Rule30/QueueVetoFuseTrackPhaseReturn.lean) undoes
E strobes of the clock, keeping the xor at the greatest differing index.
The [guard theorem](../../../Rule30/QueueVetoFuseTrackPhaseGuard.lean) then gives
the exact head bit at s. Sites s+1 through s+11 carry the Flare pattern
starting at phase 86, namely `00110001011` in increasing site order.

## Stationary detector

For s ≥ 19 and initial Flare phase 1 at the extrapolated origin, the
[residue calculation](../../../Rule30/QueueVetoFuseTrackPhaseStation.lean)
forces s = 6 + 13m with m positive. The [local gate](../../../Rule30/QueueVetoFuseTrackPhase.lean)
uses the eleven inherited cells and tolerates arbitrary data farther east.

* A high at s launches a fresh [FuseLine](../fuseline/README.md) signal
  at s−6 after 17 ordinary ticks. The [first temporal 010](../../../Rule30/QueueVetoFuseTrackPhaseReport.lean)
  at site zero, when listening from tick T, ends at T + 17 + 26m.
* A low at s locks the medium immediately. No temporal 010 ever appears
  at the station from that contact onward. A diagnostic change of the
  high to low at the instant of contact gives this same permanent veto.

The [compiled statement](../../../Rule30/QueueVetoFuseTrackPhaseResult.lean)
would require an unreachable western half and therefore provides no
compiled alarm. The [independent tests](../../../tests/python/queue_veto/test_queue_veto_fuse_phase.py)
check finite
echo examples and replay both polarities from the contact. Lean proves
the implications for all compatible rows and all later times.
