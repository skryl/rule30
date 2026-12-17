# A three-state receiver on ordinary Rule 30 ticks

The [Triple receiver](../../../Rule30/TrackQuorumTripleState.lean) has states
0, 1 and 2. A low reading advances the state modulo three. A high
reading reports if the state was zero, then resets it to zero.
From a zero start it recognizes successive highs whose separation
is one modulo three, also reporting if the first high is at a
multiple of three.

Two different paths use this receiver. Each supplies one raw bit of
an unedited orbit per ordinary tick. Absolute time enters the path
calculation only.

* [Triple.cm2 and Triple.twinCM](../../../Rule30/TrackQuorumTripleWide.lean)
  detect termination on the two fixed eight-rule Queues. This path
  uses arithmetic and no tap calibration. Every report occurs on
  a high data reading.
* [Gate.result](../../../Rule30/TrackQuorumGateResult.lean) recognizes a
  single phase of an arbitrary Queue panel. The path uses calibrated
  taps. The three-state count is optimal under the independent
  coordinate assumption below.

The [two-tick word](../duet/README.md) gives another option for
the Twin compiler with a different address calculation.

## Lifting a serial strobe signal

The [original serial reader](../../track_pair_read/overview/README.md) ignores zeros.
When it sees a high at strobe t, the action depends on t modulo
three. A strobe is P ordinary ticks. For each t, schedule three
copies of the same physical reading at the following ordinary
tick residues, in the order shown.

| t mod 3 | Action on high | First | Second | Third |
|---|---|---|---|---|
| 0 | Arm | 2 | 1 | 0 |
| 1 | Clear | 2 | 2 | 2 |
| 2 | Report if armed, then clear | 1 | 0 | 2 |

No other high is inserted. All other dates read the first blank
site beyond the advancing eastern edge. At the start of each block,
the receiver is in state 2 when the old reader is armed, and 0
otherwise. For a zero, the whole block of zeros has length divisible
by three. For a high, only the first copy can report. The third
copy sets up the next block. [Triple.coincidence](../../../Rule30/TrackQuorumTripleGap.lean)
proves the correspondence at every tick, including the gaps.

Let k be the base-four integer logarithm of t+1. Take C=4P if
P is 1 modulo 3 and C=8P otherwise. With M=C·4^k, put the three
copies at

```
u = 9(t+1)M + (3i + (r − Pt mod 3))M + Pt
```

where i runs from 0 to 2 and r is the desired residue. The inner
remainder is taken after subtraction. The [decoder](../../../Rule30/TrackQuorumTripleCalendar.lean)
recovers k as floor(log₂(floor(u/(9C)))/4), then t as
floor(u/(9C·4^k))−1 with subtraction saturated at zero. It confirms
the exact date before using the original ray.

[Triple.transfer](../../../Rule30/TrackQuorumTripleSignal.lean) applies to any
path where shifting strobe t by arbitrary multiples of 4^k leaves
the requested cell unchanged. [Triple.stable](../../../Rule30/TrackQuorumTripleWide.lean)
establishes this for the original Wide schedule by bounding its
deepest ray. The first copy occurs before 72P(t+1)(t+2) ordinary
ticks. This cost is quadratic in the *original strobe number*.
Those numbers can already be enormous at small source times.
The shorter implementation of the two photographs guarantees
repetition only through the decisive prefix. The generic theorem
here requires all three copies of every scheduled reading to agree.

## A sharp count for reading one phase

Fix a target r modulo N=2^(n+1). The starting row is a panel at
arbitrary strobe age s. Rank i is the physical tap whose value flips
under shifting the age by 2^i. For any chosen delay d(i) at each
rank, these n+1 bits are coordinates on the N possible phases.
[Phase.complete and Phase.sameMod](../../../Rule30/TrackQuorumRanks.lean)
prove existence and uniqueness of every bit tuple.

Start the receiver in state 2. Read rank i once for each i from
0 through n. Use delay N−(r mod N) for every lower rank, and add
2^n to that delay for the terminal rank. Extra full cycles fix
the dates at residue 2 modulo 3 for all lower ranks and 1 for
the last rank. The other ticks observe the advancing blank.
The lower ranks must all be low and the final rank high. This
is equivalent to the zero tuple at the translated age. Hence the
only possible report is at the [terminal appointment](../../../Rule30/TrackQuorumGateDates.lean),
before 48PN(n+1) ordinary ticks, and it occurs exactly for s=r
modulo N. The terminal high comes from the complementary half
of the actual tap cycle.

For n≥2, [TwoState.obstruction](../../../Rule30/TrackQuorumTwoState.lean)
rules out **every** binary two-state receiver on schedules of unary
readings of these coordinates, allowing arbitrary repetitions,
complements and constants. Before the earliest possible report,
the state depends on at most one coordinate. If a varying state
and an independent varying reading met, the receiver would see
all four transitions across inputs, including a reporting one.
Thus at the earliest report at most two coordinates matter. A
third can be changed to produce a false report on another phase.

The restriction fixes one delay per rank. Multiple independent
phase shifts of the same rank can expose nonlinear functions of
the lower coordinates. This proof gives no lower bound for those
schedules or for the sparse subset of valid compiler inputs.

## Verification

```sh
lake build Rule30.TrackQuorumTripleWide Rule30.TrackQuorumGateResult
python3 -m unittest discover -s tests -p 'test_track_quorum_triple.py'
python3 -m unittest discover -s tests -p 'test_track_quorum_gate.py'
```

The [Triple tests](../../../tests/python/track_quorum/test_track_quorum_triple.py) compare all
256 eight-strobe input histories. They check huge Wide dates
arithmetically and compare actual Rule 30 light cones on a smaller
stable path. The [gate tests](../../../tests/python/track_quorum/test_track_quorum_gate.py)
include every source and target pair modulo eight. Each small
phase test evolves every tick to just beyond the terminal probe.
