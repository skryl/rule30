# One cell activates an unbounded sequence of physical writes

On the [periodic background](README.md), changing site zero
from 1 to 0 activates infinitely many disjoint controllers. Each
repeatedly issues all four unary Boolean commands. At the **same
moving positions on the original row**, the corresponding cells
repeat every seven ticks. At arbitrarily late dates, equal old
targets receive different writes in the two runs. Those new values
control how the next cell uses its own stored bit.

The same effect holds on any finite initial segment of the
sequence in the presence of a second, sufficiently distant input.
The two rows then both report a result at [the stationary nine-cell
detector](README.md), and generate their own higher controllers.
One period of any higher target, read at **any settled phase**,
distinguishes the two possible answers. The consecutive changes of
the target alone suffice too.

## Physical signals

Ray j means ordinary site j−t at tick t. All positions and setup
times below describe consequences of the original row. Nothing
steers the automaton, changes a cell, or selects a command at run time.

Set A[0] and leave all other entries empty. This changes just
site zero. From tick 1900 every ray below 57 repeats after seven
ticks while ray 57 flips. In general a mark of rank m is the first
ray to flip after P = 7 × 2^m ticks while all earlier rays repeat.
The position and settling date can be found by forward search.
For m ≥ 1 let j be the position of this mark.

| Ray | Physical role |
|---|---|
| j−1 | Permanently low after setup |
| j | Flips after P ticks |
| j+6 and j+7 | Two-bit command |
| j+8 | Target R with next value u XOR (v OR R) for command (u,v) |
| j+9 | Memory B with next value v XOR (R OR B) |

After setup the raw commands, target values, and changes of the
target each have **least period 2P**. Consecutive positive ranks
are at least ten rays apart. In every settled window of 2P ticks
the active row and the idle background split at that same target.
At a split the old targets agree, the two commands differ, and
one target becomes 0 while the other becomes 1. The next tick
therefore uses an invertible operation on one memory B and a
constant overwrite on the other.

Now compare two rows with B[n] set. The first also has A[0] set
and the second leaves A empty. Their first marks occur at 57 and
980n+237 respectively. All positive ranks whose fixed positions j
from the single input obey j < 980n+15 still occur at those same
positions on the first row. The second row continues to repeat
after seven ticks through j+9. For any requested number of
controllers, n can put the second mark arbitrarily far beyond
the entire requested set.

## Comparison survives a change of phase

Take any two [comparison rows](README.md) with opposite answers.
For any positive rank choose each row's own controller. Allow
unrelated sampling dates after setup on each one. Every window
of 2P ticks still has both a split and a merge. This also applies
to two arbitrary pairs of input lanes whose first occupied
entries give opposite priority results.

The [target decoder](../stripe_quartet/SIGNAL.md) implies that a
constant XOR of two settled targets forces alignment of all the
histories to the west of the marks. Alignment must map one row's
first seven-tick failure to the other's. Otherwise one of those
rays flips where the other repeats. The two possible first
positions are 57 and 237 modulo 980. Their difference would align
a seven-bit history 22 in one western exterior with history 12 in
the other. No cyclic shift does this. Thus target XOR must vary.
Periodicity forces both transitions in every period. A period of
changes also distinguishes the answers, since identical changes
would give a constant target XOR.

The conclusions concern different classes of initial rows.
They do not show that all input bits survive. The phase-independent
identification theorem assumes a settled target of the specified
rank. The two target addresses may differ. The stationary detector
itself needs neither rank nor address tracking.

## Proof and forward replay

The Lean endpoints under `Rule30.WriteChain.Switch.Tower` are

- [Mark.boundary](../../../Rule30/CouplerStripeSwitchTowerMark.lean)
  and [Mark.next](../../../Rule30/CouplerStripeSwitchTowerSearch.lean)
  for continued growth. A pair of neighboring period-q histories
  has at most 4^q possibilities. Two identical pairs at distinct
  positions would reconstruct the same western history with a
  shift, contradicting the earlier mark.
- [Live.engine](../../../Rule30/CouplerStripeSwitchTowerControl.lean)
  and [Live.exact](../../../Rule30/CouplerStripeSwitchTowerExact.lean)
  for the commands and periods. The factor seven follows from the
  primitive western history, and the power of two from the flips.
- [one](../../../Rule30/CouplerStripeSwitchTowerSingle.lean),
  [activate](../../../Rule30/CouplerStripeSwitchTowerArray.lean)
  and [many](../../../Rule30/CouplerStripeSwitchTowerResult.lean)
  for fixed positions.
- [Result.differ](../../../Rule30/CouplerStripeSwitchTowerRead.lean)
  and [identify](../../../Rule30/CouplerStripeSwitchTowerResult.lean)
  for arbitrary sampling phase.

The rank bounds in Lean can grow extremely large. The following
shorter concrete dates and positions are separate forward replay
results. Set n = 64 and start sampling at tick 100000.

| Row | Rank-one target | Observed cycle | Recovered bit |
|---|---:|---|---:|
| A[0], B[64] | 49981 | `0010000101101000000101110000` | 1 |
| B[64] alone | 86907 | `1010111100100011111010000001` | 0 |

At target 49981 on both rows the first sampled split is at
100002. Comparing the two different target positions gives a split
at 100003. The [replay](coupler_stripe_switch_tower.py) also checks
all 28 relative phase shifts. Its independent decoder recovers the
mark history, walks west by the local inverse to the first pair
that repeats after seven ticks, and identifies its control as a
rotation of 82 or 19. This is an external readout of the trace.

```sh
lake build Rule30.CouplerStripeSwitchTowerResult
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_switch_tower
python3 -m research.coupler.stripe_switch.coupler_stripe_switch_tower
```

These are repeated writes and communication of a decision across
unboundedly many ranks. Each fixed controller becomes periodic.
The result supplies no way to feed an arbitrary high-rank result
back into an earlier rank, or to carry out a general sequence of
data-dependent operations on unbounded memory.
