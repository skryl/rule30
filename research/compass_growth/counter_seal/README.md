# A stationary detector after an unbounded two-counter comparison

Start with independent naturals X and Y. On a periodic left exterior, a finite
input patch and a blank right exterior, ordinary Rule 30 eventually displays
**0011 at sites −2 through 1 exactly when X > Y**. Lean proves the
half-open quiet interval for every source step, the first hit on success,
and permanent silence otherwise. The program has three labels.

| Label | Instruction | Nonzero exit | Zero exit |
|---|---|---|---|
| 0 | DECJZ X | 1 | 0 |
| 1 | DECJZ Y | 0 | 2 |
| 2 | HALT | | |

The initial registers are X+1 and Y+1. With N = min(X,Y)+1 the
first 2N instructions succeed. At the next X test the registers
are max(X−Y,0) and max(Y−X,0). A high X-zero bit selects the
absorbing zero exit at 0. A low bit reaches 1 with Y guaranteed
zero. That last Y instruction consumes one further Rule 30 tick.

## What the physical gates do

The first 2N+1 instructions use the
[stored-table geometry](../counter_stored/README.md).
At each post-write visit the reader finds the rightmost one and derives
the moving width, table and PC. It rewinds the upper suffix to recover
the two amounts. It reads the actual new gate bit for the successor and
computes the next stored-table delay. No earlier snapshot is needed.
At the last X visit the terminal circuit takes over the timing.

Call the last X write time T. The visiting PC, number of successful
pairs N and remaining total are symmetric under swapping X and Y.
The [phase identity](../counter_compare/README.md) makes T
and the active depth D identical for those two orders. Earlier
instruction dates and the physical displacement can differ. The
encoder uses N, so it knows how many pairs to schedule. It does
not load a list of future states or an answer bit.

At time T the three cells at W−1, W, W+1 contain 0, 0, B,
where B is the actual newly written X-zero bit. At T+1 site W
computes 0 XOR (0 OR B). On the nonzero X exit this is the
low-active Y-zero flag. The center literal is supplied as zero
because the invariant forces Y=0 whenever label 1 is reached here.
The second gate does not independently read another unbounded
amount. The general relay also admits a supplied Boolean inhibit.

The following independent interventions apply to the actual trajectory.

* Replacing the X output at W+1 at T selects the corresponding
  alternate PC and amounts in the same reader. It changes the next
  wire at W and determines whether the detector will ever fire.
* Replacing just the second output at W at T+1 determines the
  entire subsequent detection outcome with all earlier visits intact.

A low second output reaches the fixed detector first at T+1+2W.
A high output protects the detector forever against arbitrary
bits above that output. The shield and propagation use the
[period-143 socket](../../../Rule30/CompassQueueFlareSend.lean).

## Encoding and observation costs

Let S be the original launch phase, U=T+1 and H=D+2. Put

```text
K = 13 + 103U + H − S
station = 8U + 11K²
W = 13 + 13 station
R(t) = W + H − U + t = 143K² + K + S + t
```

Through tick U, S+t ≤ K. From the rightmost occupied coordinate R
a bounded square search recovers K and hence the original measured
width 2(S+t). A crop through any upper bound containing R is sufficient.
The two reserved lower rays are set by left permutivity. The wall
encoder inverts a fixed pad using two boundary histories strictly
before arming. It never needs the completed terminal output.
The calculations can be enormous, including the preparation of
the boundary histories. The signal path after the last gate is
also very long.

The simulation relation covers every source instruction. On the
absorbing X-zero branch it uses each subsequent ordinary tick
as a source self-loop. The stationary detector keeps its all-time
guarantee there without a new marker read at every tick. The
prefix reader is nonlocal, has a preselected terminal visit and
uses unbounded arithmetic. This is a fixed comparator, with no
general compilation of arbitrary halts into an all-time detector.

## Practical replay

```sh
lake build Rule30.CompassGrowthCounterSealReplay
python3 -m research compass_growth_counter_seal 2 1 --backend python
python3 -m research compass_growth_counter_seal 1 2 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_seal.py'
```

Both orders reach the last X test at tick
1394695565725221802145542928727641683918859 with depth 80.
The earlier Y tests differ by two ticks. The final X bit is
zero on (2,1) and one on (1,2).

Python replays each gate on the period-reduced physical marker
suffix. It checks ordinary Rule 30 writes, reconstructs the width
from the position and reads the complete table and balances.
A second check starts at T−1. Translating left by 13 times the
station puts the last two writes at sites 14 and 13. The
[replay proof](../../../Rule30/CompassGrowthCounterSealReplay.lean) identifies
the entire translated row with the patch used for this cone.
Python runs 28 ordinary ticks, including each of the two separate
single-site interventions. The nearby 0011 diagnostic is checked
from arming and reports a first hit 26 ticks later on (2,1).
The two edits independently reverse the outcome for both orders.
The all-time statement for the original distant detector is proved
in Lean. Python does not allocate that entire patch or run to that date.

The executable bounds the pivot table at index 36, including
the next stored-table reload. The proof has no such restriction.
The table was generated by this direct clipped C++ loop. Its low
128 bits evolve independently of every omitted bit. A zero sample
would invalidate the clip, and none occurred.

```cpp
__uint128_t b = 1;
uint64_t t = 0;
for (int i = 0; i <= 36; ++i) {
    for (; t < (uint64_t(1) << i); ++t)
        b ^= (b << 1) | (b << 2);
    uint64_t lo = uint64_t(b ^ 1), hi = uint64_t(b >> 64);
    if (!(lo | hi)) return 1;
    printf("%d\n", lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(hi));
}
```

## Proof map

The common namespace is
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal`.

| Results | Scope |
|---|---|
| [Board.preserved and safe](../../../Rule30/CompassGrowthCounterSeal.lean), [encoded](../../../Rule30/CompassGrowthCounterSealSeed.lean) | Wall placement, upper-ray identity and boundary-only encoding |
| [Board.exact, causal and contact](../../../Rule30/CompassGrowthCounterSealAlarm.lean) | All-time detector and two intervention times |
| [Board.observed](../../../Rule30/CompassGrowthCounterSealRead.lean), [reading and selected](../../../Rule30/CompassGrowthCounterSealScan.lean) | Width, register and delay recovery |
| [mounted](../../../Rule30/CompassGrowthCounterSealDirect.lean), [Mounted.visit and alternate](../../../Rule30/CompassGrowthCounterSealVisit.lean) | Generic stored-table prefixes and one-site alternatives |
| [Board.linked and intervention](../../../Rule30/CompassGrowthCounterSealRelay.lean) | Composable terminal gate |
| [Race.direct and swapped](../../../Rule30/CompassGrowthCounterSealRace.lean), [Race.visits, branch, second and terminal](../../../Rule30/CompassGrowthCounterSealControl.lean) | Comparator, two physical controls and readout |
| [Race.simulation, correct and compares](../../../Rule30/CompassGrowthCounterSealSim.lean) | Two.Realizes, halting equivalence and strict comparison |
| [Board.slice](../../../Rule30/CompassGrowthCounterSealCone.lean), [Race.exact_patch, diagnostic, prior and later](../../../Rule30/CompassGrowthCounterSealReplay.lean) | Sparse diagnostic and perturbations |
