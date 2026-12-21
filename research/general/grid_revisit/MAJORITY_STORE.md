# A moving oscillator writes two protected cells

A [signed](MAJORITY_SIGNED_ZERO.md) or [weighted](MAJORITY_SHIFT.md)
processor computes a count. Its nonzero flag, the [moving scan](MAJORITY_WORD.md)
of a supplied word, and an optional serial program produce a bit b.
A common sequence of 25 identity instructions clears the unknown
eastern history from the first 90 cells of a moving interval. Two
further instructions select **any function of b into two bits**.

The two outputs reach ordinary site 0 in turn. The first controls
whether to toggle the second. The resulting register increments every
four ticks in moving coordinates. On a longer slide, the two generated
bits also control the carry into a third. The same Rule 30 row runs
throughout. Every time and place for the observations below is fixed
before the processor inputs are loaded.

A [second exit](MAJORITY_NAND.md) uses the finite two-bit profile
to compute NAND and restore an arbitrary stream of further inputs.
That exit can feed a fixed all-time alarm.

A [compact register](MAJORITY_TURN.md) accepts a generated sign
command on a two-bit operand, advances four rays at a time, and
feeds Boolean operations to each newly reached stationary site.

## Example

A signed `AS` launch with no added operand or serial arithmetic
releases its answer at tick 564. Let g and u be the bits received
at site 0 at ticks 16018 and 16106. At tick 16110 the raw value at
site −4 is g XOR u. The opcode specifies g(0), g(1), u(0), u(1)
as four bits from low to high.

| Opcode | Signed pins | Computed b | g | u | Site −4 |
|---|---|---|---|---|---|
| 2 | 11 | 0 | 0 | 0 | 0 |
| 2 | 10 | 1 | 1 | 0 | 1 |
| 14 | 11 | 0 | 0 | 1 | 1 |
| 14 | 10 | 1 | 1 | 1 | 0 |
| 10 | 11 | 0 | 0 | 0 | 0 |
| 10 | 10 | 1 | 1 | 1 | 0 |

Opcodes 2 and 14 keep b while choosing the second output independently.
They differ only in the literal of the last Boolean instruction.
That literal is compiled into the initial row. It can require several
initial cells. Each original processor pin occupies a single site.
Opcode 10 duplicates b. In a separate diagnostic run, flipping the
incoming b before the common prefix reverses both received copies.

## How the eastern interval becomes known

Index a westbound cell by j when it lies at site L+j−t at ordinary tick t.
Then its next value is

```text
x′[j] = x[j−2] XOR (x[j−1] OR x[j]).
```

The interval starts at j = 29 with the two cells (0,b). Its western
neighbors carry [serial instructions](../lamp_stop/BORROW.md). If
the highest known cell is 1, the next tick determines one **additional**
cell, regardless of the previously unknown value there. A bit-parallel
Lean certificate tracks this growing width and the exact values within it.

A seven-tick Boolean instruction with opcode 2 and literal 0 leaves
the bit in place. After 25 repetitions, 91 cells are known for b = 0
and 98 for b = 1. These two states are independent of everything to
the east at entry. Two final instructions select the desired map in
14 ticks. One correction pair releases the result at tick n, 190 ticks
after this stage began. The prefix through j = 29 agrees with a phase
of the [period-28 register](../../transit/wake/README.md). The ordinary
incoming pairs now cycle through 00, 00, 00 and 11.

After 128 more ticks the prefix through j = 118 agrees with the
certified profile at phase

```text
4 · (1−g) + 8 · (g XOR u).
```

All 32 cases, including the arbitrary eastern continuation, are
checked in Lean. With L a multiple of 28 and L+30−n congruent to 14
modulo 16, the physical receptions are

| Tick | Site 0 | Other physical value |
|---|---|---|
| L+30 | g | |
| L+118 | u | g at −88 |
| L+122 | | u XOR g at −4 |
| L+214124 | c | g at −214094 and u at −214006 |
| L+214128 | | c XOR (g AND u) at −4 |

The last two lines use the sufficient bound
`n + 16·214124 ≤ L + 214124`. The bit c comes from the actual
eastern wake. Its independent initialization in this construction
remains open. The extended AVX-512 run of opcode 14 with signed
inputs 10 had L = 3227924, so g and u reached site 0 at ticks
3227954 and 3228042. At tick 3442048 the three raw values were
111. At 3442052 the result at site −4 was 0.

## Third protected address

An accelerated replay of the marked seed suggested a repeating
214124-site profile. The [packed certificate](../../../Rule30/GridRevisitMajorityHigherShiftStoreChart.lean)
checks only the profile itself. Its proof does not depend on the
replay being correct. At delays 4, 8 and 16 the first mismatches
occur at j = 30, 118 and 214124. Each mismatch is a permanent
complement at that delay. Every intervening site except the three
guards is high at least once in sixteen ticks.

For every marked continuation, advance the comparison phase as
needed at each protected address. A shift by the complement delay
preserves the entire preceding prefix. At every other site the next
high predecessor forces agreement within sixteen ticks. This proves
convergence by tick 16j through every j ≤ 214124, independently of
the arbitrary eastern history. At phase zero the three raw bits
increment as an ordinary binary number every four ticks forever.

## Writing higher addresses

A separate mode writes the live answer directly to any selected
[protected address](../../transit/wake/README.md) Jᵢ. The program
prepares arbitrary lower bits. It chooses a phase of the western
profile from those bits and the fixed travel duration. One correction
pair compensates for flips during travel without inspecting b. After
arrival, changing b reverses the entire future trace of the selected
address and leaves the earlier addresses unchanged.

For i = 2 this gives a short alternative to the long slide. Site 0
receives two programmed bits followed by the computed answer. The
next write to site −4 toggles the answer by the AND of the first
two bits. Higher choices allow a signed AND of any two lower
addresses by suitable auxiliary values. The preparation of the
lower register can depend jointly on its chosen contents and can
be very large.

## Limits

These are scheduled physical writes on one unmodified orbit. They
use a fixed period-28 western background and blank eastern background.
The observer reads the results at specified dates. The [all-time
detector](MAJORITY_WORD.md) uses a different western background.
No detector for arbitrary future halting on this register has been
established. The first-trajectory scan is fitted, and an all-time
receiver for the later unencoded valuation-dependent failure remains
open. The register increments indefinitely. General repeated
programmable updates, an efficient complexity reduction, and
universality remain open.

## Reproduction

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_majority_split 10 14 --program AS
python -m research.general.grid_revisit.grid_revisit_majority_split 11 10 --program AS --flip generated
python -m research.general.grid_revisit.grid_revisit_majority_store 11 11 00100 --program AS --verify-seed
RULE30_SHIFT_STORE=1 python -m unittest discover -s tests/python/general -p test_grid_revisit_majority_store.py
RULE30_SHIFT_STORE=1 python -m unittest discover -s tests/python/general -p test_grid_revisit_majority_split.py
```

Add `--upper` to the first command for the longer three-address
replay. The corresponding test needs `RULE30_SHIFT_UPPER=1`.
All native diagnostics use the existing accelerated sampler.

* [Deposit](../../../Rule30/GridRevisitMajorityHigherShiftStore.lean),
  [station](../../../Rule30/GridRevisitMajorityHigherShiftStoreStation.lean),
  [logic](../../../Rule30/GridRevisitMajorityHigherShiftStoreLogic.lean),
  [scripts](../../../Rule30/GridRevisitMajorityHigherShiftStoreProgram.lean)
  and [both launchers](../../../Rule30/GridRevisitMajorityHigherShiftStoreBoard.lean)
* [Chart interpretation](../../../Rule30/GridRevisitMajorityHigherShiftStoreProfile.lean),
  [convergence](../../../Rule30/GridRevisitMajorityHigherShiftStoreConverge.lean),
  [binary clock](../../../Rule30/GridRevisitMajorityHigherShiftStoreClock.lean)
  and [all three arrivals](../../../Rule30/GridRevisitMajorityHigherShiftStoreAdd.lean)
* [Controlled toggle](../../../Rule30/GridRevisitMajorityHigherShiftStoreSwitch.lean)
  and [controlled carry](../../../Rule30/GridRevisitMajorityHigherShiftStoreControl.lean)
* [Expansion](../../../Rule30/GridRevisitMajorityHigherShiftStoreFan.lean),
  [two-output table](../../../Rule30/GridRevisitMajorityHigherShiftStorePair.lean),
  [phase calibration](../../../Rule30/GridRevisitMajorityHigherShiftStorePhase.lean),
  [physical matching](../../../Rule30/GridRevisitMajorityHigherShiftStoreSeed.lean),
  [two receptions](../../../Rule30/GridRevisitMajorityHigherShiftStoreSplit.lean)
  and [full programs](../../../Rule30/GridRevisitMajorityHigherShiftStoreAttach.lean)
