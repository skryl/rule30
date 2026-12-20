# A moving zero test that retains the count

Two neighboring cells move left by one site per tick. They start
with the literal pair `0,c`, where c is an independent control.
Their first change tests whether a wait had positive length. With
zero wait they hold the same value forever. With positive wait the
first change can take arbitrarily long to arrive.

The same two cells carry the full count in their subsequent trace.
There is a Lean proof that any requested precision can be recovered
from these cells. That recovery is an external decoder. The first
change itself is a local event on the orbit. The observer here starts
at a launch whose time and position depend on the count. A stationary
alarm recognizing this change from initialization remains open.
A [different attachment](EPOCH.md) uses the first live positivity
test to drive a stationary alarm while the unary count survives.

## Try it

Build `orbit_fast` for the direct Rule 30 replays.

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_hold 8 1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_hold 8 1 --edit 3
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_distance 10 01 1
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_phase_fork_wake_subtract*.py'
```

In the first example the live pair is `01` through local tick 4.
It changes to `11` at tick 5. Replacing the held 1 at local tick 3
changes the pair at tick 5 to `10`. At tick 6 the two branches
have the same right bit. The intervention is a diagnostic.
The ordinary run has no edits or online inputs.

In the third example both input positions differ. The two raw
comparison cells read 0. The moving pair starts at physical
site −20,936 on tick 109,350 and first changes four ticks later.

## Where a computed count comes from

Read two arbitrary words A and B of length n in parallel. For each
index i load the following eleven operands into the physical XOR
program. Each operand is in a separate 5,511-cell section.

| Operand positions | Contents | Effect |
|---|---|---|
| 0, 1 | Aᵢ, Bᵢ | Starting from 1, compute equality in a raw cell |
| 2 through 8 | Seven zeros | Keep the equality bit |
| 9, 10 | !Bᵢ, !Aᵢ | Restore the initial 1 |

Each incoming 0 adds 34 ticks. The two A-dependent contributions
are Aᵢ and !Aᵢ. The equality bit controls eight contributions.
The result for this block is therefore one fixed charge plus
eight charges if Aᵢ and Bᵢ differ. One last XOR with !c sets c.
The input contains complemented copies of the operands. It contains
no equality bits, mismatch count or final answer.

An independent request at record `4*r` adds 36,720 ticks per r.
Writing K for `135*r + Hamming(A,B)`, the launch date is

```text
T = 11826 + 4097*(11*n+1) + 34*n + 2681 + 272*K
```

At local tick u, read two adjacent cells starting at
`-5511*(11*n+1) - 3533 + T - u` on tick `T+u`. Their first
change occurs iff the words differ or r is positive. For fixed n
the western installation is independent of A, B, c and r. Both
extreme tails are ultimately periodic. The western period can
depend on n. The finite replay constructs just the portion needed
by the sampled light cone.

## Why this keeps working at unbounded delay

The [serial launch](SERIAL.md) has a 14-tick final guide. The
initial western row is computed by inverting the guide from the
blank tape and then reversing the preceding idle clock. Every
inverse tick needs only two bits of memory, so a periodic terminal
row has an ultimately periodic initial row.

In the on-time case the west is completely blank at launch.
An input pair `00` leaves `0,c` unchanged. For a late launch, the
first 14 extra idle ticks replace the guide. This produces a finite
nonempty patch on the otherwise blank west. The leftmost high
moves left at speed one and cannot disappear. Consequently the
west is still nonempty when the delayed command actually launches.

Viewing that half-row in right-moving coordinates, a full waiting
cycle acts by a unitriangular permutation. For every i there is a
first ray where a wait of 2^i differs from zero. Call its distance
from the interface tap i, counting from zero. These distances
strictly increase. All waits with exactly i trailing binary zeros
first differ there. The first few distances are 4, 6, 8, 9, 13, 15
and 19. The register holds `0,c` through local tick
`floor(tap i / 2)` and changes on the next tick.

An incoming digit `a,b` changes the register `p,q` to
`a XOR (b OR p), b XOR (p OR q)`. On even taps the right bit
becomes !c. On odd taps the pair first becomes `1,c`, and the
next right bit is independent of c. Before that first change,
replacing just the held bit redirects all future register outputs
as if the new value had been loaded originally.

The initial single-pin version waits 36,720 ticks per unit. Its
launch at `55332+36720*k` starts on ray −57,928. The arithmetic
version uses units 135 times shorter. Multiplication by the odd
integer 135 is invertible modulo every power of two. This transfers
all finite observations, including the first change and count
recovery, to the arithmetic version.

## Proofs

* [Lane](../../../Rule30/GridRevisitPhaseForkWakeSubtractLane.lean)
  proves the serial update, preservation of first differences and
  single-cell causal propagation through any number of later stages.
* [DialRead](../../../Rule30/GridRevisitPhaseForkWakeSubtractDialRead.lean)
  gives the general finite-panel version, with three subsequent
  staggered processors reading all precisions of one wait.
* [Hold](../../../Rule30/GridRevisitPhaseForkWakeSubtractHold.lean),
  [clock](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldClock.lean)
  and [port](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldPort.lean)
  prove the persistent marker, timing and live Boolean responses.
* [West](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldWest.lean)
  proves common ultimately periodic tails. [Read](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldRead.lean)
  proves the physical detector, arbitrary lateness and causal edit.
* [DenseRead](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldDenseRead.lean)
  attaches this to a generated variable delay and proves retention.
* [Distance](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldDistance.lean)
  and [DistanceInput](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldDistanceInput.lean)
  give the full arithmetic construction, disjoint operand sites,
  raw equality cells and the first-change criterion.
