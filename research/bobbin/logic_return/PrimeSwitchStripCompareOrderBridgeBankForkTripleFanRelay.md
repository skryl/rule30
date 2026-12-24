# The computed answer controls writes at every higher rank

The [three-input gate](PrimeSwitchStripCompareOrderBridgeBankForkTripleFanDirect.md)
writes X = Z XOR (A AND B) at ray 87867 on tick 220502.
Every 16 ticks it writes the complementary value of the previous
visit. Keep those same eight finite initial rows, each blank outside
sites 0 through 69. No preparation depends on a later target.

At **every higher register**, one common observation time gives a
physical update whose sensitivity to X depends nonlinearly on A
and B. The stored target also acquires a three-way interaction
on that single tick. The times can be chosen in increasing order
so that one reception finishes before the next flight begins.

## What changes at each target

Read the most recent output X at 87867 before a flight. Its age
at the start of the flight is at most 15 ticks. The register
continues updating during that delay. For fixed A and B, the two
values of Z give identical earlier rays and opposite values at
87867 on every intervening tick. A common sequence of lower
updates preserves the distinction.

At the chosen time the receiving register applies the following
operation. The constants and the four offsets V depend on the
chosen rank and time.

```text
selected(A,B) = w XOR ((A = f) AND (B = g))
pulse         = V(A,B) XOR (selected(A,B) AND X)
new           = old XOR pulse
```

For one exceptional choice of A and B, reversing X has a different
effect on the action than for the other three choices. The pulse
repeats every target half-period. The old target complements
between these repetitions.

Across the eight preparations the old target table has even XOR
parity and the new table has odd parity. For three input bits this
means that the coefficient of the full product A·B·Z was zero
and becomes one. Prior target values can differ across preparations.
An opposite action therefore need not produce opposite new bits
on a particular pair of runs.

[Continuous distinction](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCarry.lean) ·
[Nonlinear dependence](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanInteraction.lean) ·
[New three-way interaction](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRise.lean) ·
[All ranks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRelay.lean)

## Two physical checks of the transfer

A ray with index j means physical cell j−t on tick t. On the path
toward a receiving control its index increases by two per tick.

* One of 87867, 87870 and 87874 carries X up to a common sign for
  the two choices of Z. This emitter is reached within three ticks.
  The two launches have equal accumulated XOR masks exactly when
  the action is sensitive to X.
* Another description gives a single direct launch with zero net
  XOR mask on all eight rows. Every right-moving path starting at
  ray 87867 or 87868 after tick 312896 carries all 256 three-input
  Boolean functions among its first 2127 samples. One such cell
  already contains the exact receiving pulse. Its remaining path to
  the receiver is verified on the actual orbits.

Both claims include a separate sensitivity proof for a diagnostic
change at launch. Ordinary trajectories require no change. The
input-dependent formula gives the behavior on the encoded runs.
It does not assert that a flip of one cell at 87867 while everything
else is fixed would also change the complete downstream computation.

[Nearby emitters](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanNear.lean) ·
[Physical masks](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanTransfer.lean) ·
[Truth offsets](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanCatalog.lean) ·
[Direct flights](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanRoutes.lean)

## Why there is always another operation

The eight inputs are the eight phases spaced four ticks apart.
Let F(t) be the XOR of these eight target bits. Then F(t) XOR
F(t+4) is the XOR of the bits at t and t+32 on the reference
orbit. If F never changed during one target half-period, each
32-tick block would return its initial target bit. This contradicts
the complementary return. F itself returns after that half-period,
since all eight bits complement. Thus some tick changes F from
zero to one. A bounded search on the fixed reference row locates
it. The search describes what to observe, with no steering of the
automaton.

[Phase cancellation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanParity.lean) ·
[Increasing schedule](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSelect.lean)

Lean reuses the kernel checkpoint for ray 87867 to obtain its
32-tick waveform. The local rule forces a periodic continuation
through ray 92120. Each intermediate site has a high once or more
per cycle, erasing dependence on the next site's previous value.
The first 4254 positions from ray 87867 therefore settle within
the stated bound. The finite offset verification covers both
address parities, four time residues and 256 tables.

[Waveform](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanTrace.lean) ·
[Continuation](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanWave.lean) ·
[Forced settlement](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSettle.lean) ·
[All launch times](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanFunctions8.lean)

The [native replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_relay.py)
checks 32 frames through the entire emitting region on each of
the eight inputs. The infinite result uses the phase argument
and the clock theorem. No numerical value of the next address
is needed.

```bash
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_triple_fan_relay
```

The eight rows keep using the same three encoded bits. The
observation schedule is fixed. It remains open to use newly
written higher results to select independent memory operations
while retaining an evolving program and data.
