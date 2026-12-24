# A two-input result controls every higher register

Four fixed finite rows, blank outside sites 0 through 37, carry
two bits R and S. On each row, ray 32 sends R into a register at
400 that already holds S. Its new value at tick 523 is S XOR R.
The same four rows then perform a sequence of nonlinear writes to
strictly increasing addresses. Each write has a physical sender,
a direct path and a receiving bit. The entire path has zero net
XOR mask on all four inputs, even for odd destination addresses.

A ray with index j is the physical cell at j−t at tick t. The
initial row is the blank-background word 0x2473 advanced in ray
coordinates by 4R+8S ticks. This phase encoding changes several
cells. It reproduces the lower computation of the independent
[three-pin controller](PrimeSwitchStripCompareOrderBridgeBankFork.md)
with its first pin fixed low.

[Encoding and surviving addresses](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFan.lean) ·
[First transfer](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanUse.lean) ·
[Increasing addresses](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRank.lean)

## Why both inputs matter

Let j be the next target to observe, with half-period h = 16·2ⁿ.
Set d = ⌊(j−402)/2⌋. At a common tick u, register 400 contains
R XOR S up to a fixed inversion. At u+d, the target's update is

```text
new = old XOR a XOR ((R = f) AND (S = g)).
```

The three constants depend on the selected target and time. For
one input pair the write action differs from all three others.
Either bit therefore chooses whether changing the other bit affects
the operation. Every h ticks the action repeats with the opposite
old target.

The timing proof works on a single reference orbit. For a sender
with half-period 2p, compare its bits p ticks apart. Their XOR D
complements under a shift of p. Take V to be the XOR of four
receiving pulses at times t+d, t+d+p, t+d+2p and t+d+3p.

If D and V were never both true in an h-tick interval, then V at
each t in the first p ticks of every 4p block would be the XOR of
two boundary terms, at t and t+4p. Each term is the receiving pulse
at that offset gated by NOT D. For D zero, this identity follows
from V at t+p being zero. For D one, both terms and V vanish.
Summing by XOR over the blocks cancels all interior terms. The two
outer ends agree because h is a multiple of 4p and the lower prefix
returns. That contradicts the complement of the target. Here p is
four. The resulting odd four-entry table has one exceptional input.

[Parity identity](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcParity.lean) ·
[Existence in every window](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcCross.lean) ·
[Physical four-row table](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcGate.lean) ·
[Bounded search](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcPlan.lean)

## Where the nonlinear signal comes from

Start at ray 400 for an even target or 401 for an odd one. Follow
the right-moving path by adding two ray indices per tick. At every
start time from tick 752 onwards, all 16 Boolean functions of R and
S occur in the first 96 samples of this path. Lean checks the
512 offsets for both parities, 16 time residues and 16 truth tables
and proves recurrence of the whole prefix through ray 591.

In particular, one of these cells already holds exactly the
nonlinear action that will reach j−2. Its remaining flight has a
common zero mask and actually drives the next target update. A
separate diagnostic theorem shows that flipping just the emitting
cell at launch flips the write, with the guard and prior target
held fixed. The ordinary runs use no intervention.

[Checked offsets](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanGrid.lean) ·
[All times](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanFunctions.lean) ·
[Direct transmission](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanContact.lean) ·
[One increasing schedule](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSeries.lean)

## Loading a third operand

For one selected rank, the initial row can include an additional
phase shift by h. That complements the old target without changing
any lower bit after settling. Choosing this shift from the reference
value and the desired old bit C covers all eight input cases at
one common date. Support now extends at most to 37+2h. Relabeling
the two control polarities and the initial target polarity gives
the raw output C XOR (R AND S).

[Independent target](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanLoad.lean) ·
[Eight recurring actions](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRun.lean) ·
[Both legs and Toffoli](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCircuit.lean)

The unbounded sequence uses the original four inputs. Their old
targets can differ. The independently loaded third operand is
proved for a selected rank, and its encoding can depend on R and S.
The offset table locates an actual signal on each path. It gives
no independent programming of future receiver functions. All the
selected actions occur on a fixed schedule. Feeding a remote answer
into a subsequent instruction with usable memory still needs a
construction.

## Finite replay at ray 87867

[The fixed eight-input construction](PrimeSwitchStripCompareOrderBridgeBankForkTripleFanDirect.md)
now has a Lean proof of the exact address, causal path and write
at tick 220,502. The following replay uses a later visit.

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan.py)
checks the first target numerically. The general theorems above do
not rely on this address. At tick 176768 the reference prefix
through 87866 repeats after 16 ticks, and the prefix including
87867 returns after 32. At the first selected time after the
theoretical settling bound, u = 1405857, the following events
occur on each row.

| Tick | Ray | Value |
|---:|---:|---|
| 1405857 | 400 | R XOR S |
| 1405858 | 403 | R AND NOT S |
| 1405859 | 405 | NOT (R AND NOT S) |
| 1449589 | 87865 | NOT (R AND NOT S) |
| 1449589 | 87867 | C |
| 1449590 | 87867 | C XOR NOT (R AND NOT S) |

In this example the extra initial phase is simply 16·(1−C),
independent of R and S. For a raw Toffoli output, use 16·C and
invert the label of S. The program checks all eight rows from
tick zero, subtracting an exact multiple of 32 from the late
observation times after verifying the prefix return. It inspects
every edge from 403 and 405 to the receiving control, with masks
one and zero respectively.

```bash
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan
```
