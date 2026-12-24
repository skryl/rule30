# Two cell probes replace the straight-line test

[Spine](TWIN_GATED_BUNDLE_CHAIN_SPINE.md) follows one probe and
compares its position with a fixed line in spacetime. **Tandem uses
a second physical first-low scan instead.** A fixed controller now
branches entirely on single Rule 30 cells and bounded internal states.
It never compares coordinates, checks elapsed time, or tests whether
the probes meet.

The probes are external and share control even at unbounded separation.
This still supplies an unbounded resource. No Rule 30 mechanism for
that coordination or local recognition of genuine visits is known.

## Two views of one evolving row

Use the same machines, input row, periodic western stock and blank
east as Spine. Denote the current argument by i and the successor by n.
Put

```text
P = 8224 G          E = 5 G − 1       B = P + E
Q(k) = k div B      u(k) = k mod B
point(r,p) = (15 p, 181116 G r).
```

These coordinates are ticks and rays. The physical site is tick +
408 − ray. On a row with front y, the sample at point(r,p) is high
for P r ≤ p < B r + y and low at equality with the upper bound.
When r is a multiple of d, the translated view has the original stock,
zero rear and front B r + y − p throughout that interval, endpoints
included. See `Tandem.threshold` and `restore`.

The data probe starts each transition with front d i. The clock probe
starts with front d u(i), except on the first transition when both
start at the origin with front d i. Let ρ be one initially and two
thereafter. One bit records this distinction.

## Data, then clock

1. At outward step k use r = k + 8 d Q(k) and p = B r + d k.
   Data samples point(r,p). Clock moves to point(r + ρ d Q(k),p).
   The first data low occurs at k = i.
2. Data reads the stop wire. A low ends execution. Otherwise the
   [three serial fields](TWIN_GATED_BUNDLE_CHAIN_JUNCTION.md)
   supply multiplier a, adjustment z and payment w. Put c = w+d−z.
   The table guarantees a i + c = d n and 0 < c < B.
3. Both move from the outward endpoints by point(H,B H−d u(i))
   where H = d (1 + u(i) div E). This includes the bounded reading
   interval. The clock now has d i pulses left.
4. The clock starts at t = 0 and samples until its first low. Both
   probes use the following displacements from their step 3 positions.

```text
J(t)  = Q(t) + (a t + c) div (d B)
s(t)  = (2 d − 1) t + 4 d J(t)
clock = point(s(t),          B s(t) + d t)
data  = point(s(t) + d J(t), B s(t) + d t)
```

5. The clock low occurs exactly at t = i. The controller uses no
   equality test for this fact. Both probes repeat the step 3
   displacement with u(i) replaced throughout by
   `v = ((a t+c) div d) mod B`.

At this low J(t) = Q(i) + Q(n) and v = u(n). Both total frame
increments are multiples of d. The two later views at the same tick
again have the required fronts d n and d u(n). The periodic stock
returns in both. `Tandem.returns` proves the whole-row invariants.

## What the controller knows

Only differences of Q and J control strides. They repeat every B
and d B steps respectively. The two residues determining step 3 and
step 5 also repeat with those periods. All field scans are bounded
by G. The closed forms use unbounded variables for the proof and
independent replay only. `clockOne`, `clockTwo`, `motion`, `motionBack`,
`safe` and `settleLink` certify the schedules and causal motion of
each probe separately.

`Tandem.correct` proves exact termination for the fixed 719-label
interpreter and its external controller. The physical background has
the same period 930,630,357,143,897,904 as in Spine. The signal at
a visited stop wire gives the answer. The proof makes no claim about
that wire at arbitrary spacetime positions. By `history`, at a later
visit with argument i the probes are **181116 G d Q(i) cells apart**.
That distance diverges on every infinite run. Instantaneous joint
control is not a local mechanism.

## Verification

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_tandem.py
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tandem
```

The independent planner derives the expected cells and displacements
from the source table. The replay controller receives only the two
dimensions, a first-visit flag and cell readings. Synthetic tests cross
the large phase boundaries and exercise separated probes. Two small
AVX-512 cases check actual Rule 30 samples, including a later stop.
The probes coincide in both small cases. The unbounded separation
and full interpreter rely on the Lean proof.
