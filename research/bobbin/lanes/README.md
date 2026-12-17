# What can steer the stationary six-site register?

The [six-site loop](../loop/README.md) uses a
[stationary return](../../hidden_tile/holly_four_station/README.md)
that admits either of two operations, N and C, on each turn.
Allow an arbitrary infinite stream of these operations, including
aperiodic streams. **Every nonhalting register still repeats with
period three after its first turn.** Every report from a viable
start has a single sufficient operation that can be read directly
from one physical site before the report.

This classifies the particular stationary controller and its
detector. It places no general limit on the five-rule FIFO, on
Rule 30 outside the certified preparations, or on other detectors.

## The live orbit and the stop

Use T = 69,537 ticks per turn and number turns from zero.
The queue can start in one of eight states.

| State | Four slots | Next under N | Next under C |
| --- | --- | --- | --- |
| 0 | 0100 | 3 | 2 |
| 1 | 0010 | 0 | 0 |
| 2 | 1000 | 4 | 4 |
| 3 | 1001 | 1 | 1 |
| 4 | 0000 | 4 | 4 |
| 5 | 1100 | 2 | 3 |
| 6 | 0001 | 1 | 1 |
| 7 | 1010 | 0 | 0 |

From states 4 and 2 the first zero turn is 0 and 1 respectively.
At state 5 only the first operation matters for entry to the live
cycle, with C selecting it. The cycle is 0 → 3 → 1 → 0. A C in
state 0 interrupts it and enters state 2. The following turn reaches
state 4 and remains there. [The classification](../../../Rule30/BobbinLanesTable.lean)
holds for every stream, without a periodicity assumption.

The [fixed detector](../../../Rule30/BobbinLanesAlarm.lean) fires
at 965 + kT precisely on zero turns k, and at no other ticks.
The [six adjacent sites](../../../Rule30/BobbinLanesShow.lean)
2558 through 2563 at offset 64,013 show the live cycle
`001000`, `110000`, `001101` in one of three phases. The four queue
slots and admitted values also repeat on every surviving trajectory.
The remainder of the physical row may still change.

## How much data can affect a report?

The [operation pin](../../../Rule30/BobbinLanesPin.lean) is site 2446
at offset 64,233. It is high for N and low for C. Given a positive
report from any start other than 2 or 4, some pin sample at least
75,806 ticks earlier suffices to preserve that report on **every**
valid preparation with the same initial packet and matching sample.
The rest of the operation sequence may differ.

If each operation depends on at most one input bit, the accepted
function of the input is a disjunction of literals. This allows
repetition, negation and constants. With the same initial state,
two distinct input flips cannot each veto the same positive answer.
In particular AND and XOR of two independent bits cannot be
implemented in this way. [The proof](../../../Rule30/BobbinLanesCube.lean)
concerns how control operations are selected. A data encoder that
already combines several bits into a single operation can exceed
this restriction.

Conversely, [interleaving three streams](../../../Rule30/BobbinLanesRouter.lean)
gives a selector. Start in state 0, 1 or 3 to test the C operations
on turns congruent to 0, 1 or 2 modulo three. The first selected C
on turn j gives the first alarm at 965 + (j + 2)T. A fixed triple
of finite data streams padded by N admits one encoding with common
periodic exteriors for all three choices of start.

## Where the program was stored

For two valid preparations whose operations first differ at turn k,
their first differing initial site **looking west from −1** is

    j(k) = −61,787 − 69,537k.

[The spatial proof](../../../Rule30/BobbinLanesSeparate.lean) gives
an equivalence. The first k operations agree exactly when the first
k of these initial sites agree. A site's value can depend on earlier
operations. For example, NN, NC, CN and CC give the two sampled raw
bits 00, 01, 11 and 10 respectively.

[The delay bound](../../../Rule30/BobbinLanesCell.lean) compares two
valid preparations with the same initial packet. If their detector
readings differ at tick t, then their first differing western site j
satisfies t ≥ 78,252 − j. Moreover a one-cell variation between valid
preparations cannot change the initial packet. It could change a
report only at one of the sites j(k). This is a necessary condition.
An arbitrary flip at such a site need not leave a valid preparation.

The bound is [attained](../../../Rule30/BobbinLanesRay.lean) on
pairs differing in their western programs. Compare all N with a
single C on turn 3r, both starting in state 0. The rightmost
disagreement travels at speed one from j(3r) to the operation pin.
The six-site register still reads `001000` on both at the start of
that turn. Exactly 75,806 ticks after the pin sample, the second row
first signals. The western exteriors can differ between these runs.

## Two kinds of deadline

* If the instruction stream repeats with period s starting at
  turn m, reading the detector on turn m + 3s + 2 decides whether
  it ever fires. If s is divisible by three, m + s + 2 suffices.
  [The longer bound](../../../Rule30/BobbinLanesDate.lean) is sharp
  for m = 0 and every s coprime to three. Start in state 5 and
  choose C exactly on multiples of s.
* Suppose a family shares the entire initial half-line west of
  −61,786 − 69,537k. The eastern input may be arbitrarily long.
  There are at most [6 · 2ᵏ report profiles](../../../Rule30/BobbinLanesCapacity.lean).
  The [six profiles](../../../Rule30/BobbinLanesProfile.lean) for one
  program are attained under all C, with first zero turns 0 through 5.
  Three packet cells at 4, 6 and 7 and the k western sites determine
  a [finite lookup table](../../../Rule30/BobbinLanesResult.lean).
  A [common reporting deadline](../../../Rule30/BobbinLanesBound.lean)
  exists even without a supplied temporal period. The same profile
  and deadline bounds hold for distinct western backgrounds with
  a common spatial preperiod and period summing to at most
  61,786 + 69,537k.

The second argument proves existence of a table and deadline.
It gives no method to compute them from the width alone. Whether a
periodic spatial exterior by itself forces a temporally periodic
instruction stream remains open. Allowing unbounded western
insertions also leaves room for longer programs.

## Reproduce from the repository root

```sh
lake build Rule30.BobbinLanesResult
make orbit_fast preload_fast
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_lanes.py' -v
python3 -m research.bobbin.lanes.bobbin_lanes NNNCNN --compare NNNN
python3 -m research.bobbin.lanes.bobbin_lanes NCCN
```

The [replay](bobbin_lanes.py) samples the operation pin, six-site
register and scheduled spatial reports on the actual Rule 30 cone.
NNNCNN first differs from NNNN at site −270,398 and first signals
at tick 348,650. The two C operations in NCCN miss the selected lane.
Python checks the requested finite prefix. Lean proves the all-time
statements.
