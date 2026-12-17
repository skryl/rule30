# Local transformations of controlled strips

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [Exactly which actions can a controlled strip perform?](actions/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find TRANSIT_ACTIONS
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Exactly which actions can a controlled strip perform?](actions/README.md) | [transit_actions.py](actions/transit_actions.py) | [1 of 11](../../Rule30/TransitClassification.lean "Rule30.TransitClassification") |
| [What a moving sensor can tell about marked commands](bell/README.md) | [transit_bell.py](bell/transit_bell.py) | [1 of 7](../../Rule30/TransitBellWrite.lean "Rule30.TransitBellWrite") |
| [When a moving alarm sees a silent copy](bracket/README.md) | [transit_bracket.py](bracket/transit_bracket.py) | [1 of 7](../../Rule30/TransitBracketGeometry.lean "Rule30.TransitBracketGeometry") |
| [Two ticks to write the operands of the next operation](burst/README.md) | [transit_burst.py](burst/transit_burst.py) | [1 of 2](../../Rule30/TransitBurstFeedback.lean "Rule30.TransitBurstFeedback") |
| [One column, invariant labels and cycle counts](columns/README.md) | [transit_columns.py](columns/transit_columns.py) | [1 of 11](../../Rule30/TransitZeroCount.lean "Rule30.TransitZeroCount") |
| [How much space can one exterior need?](cost/README.md) | — | [1 of 5](../../Rule30/TransitCost.lean "Rule30.TransitCost") |
| [Testing for a halt along a moving path](drift/README.md) | [transit_drift.py](drift/transit_drift.py) | [1 of 3](../../Rule30/CompassQueueAlarmEdge.lean "Rule30.CompassQueueAlarmEdge") |
| [Counting physical actions across all exteriors](entropy/README.md) | — | [1 of 3](../../Rule30/TransitEntropy.lean "Rule30.TransitEntropy") |
| [Register operations at a controller return](factors/README.md) | [transit_factors.py](factors/transit_factors.py) | [1 of 13](../../Rule30/TransitReturnExact.lean "Rule30.TransitReturnExact") |
| [A comparison chooses a stream of reversible gates](fetch/README.md) | [transit_fetch.py](fetch/transit_fetch.py) | [1 of 7](../../Rule30/TransitFetchGate.lean "Rule30.TransitFetchGate") |
| [Two readings along a moving path](film/README.md) | [transit_film.py](film/transit_film.py) | [Open](../../Rule30/TransitFilmAlarm.lean "Rule30.TransitFilmAlarm") |
| [Every sufficiently high carry ray sees the whole truth table](front/README.md) | [transit_front.py](front/transit_front.py) | [Open](../../Rule30/CompassFourMemory.lean "Rule30.CompassFourMemory") |
| [Two counts drive a NAND at a fixed station](gauge/README.md) | [transit_gauge.py](gauge/transit_gauge.py) | [1 of 9](../../Rule30/TransitGaugeRelay.lean "Rule30.TransitGaugeRelay") |
| [An instruction every five ticks](instruction/README.md) | [transit_instruction.py](instruction/transit_instruction.py) | [Open](../../Rule30/TransitInstructionProgram.lean "Rule30.TransitInstructionProgram") |
| [A recurring gate that sends its answer into a carry scan](junction/README.md) | [transit_junction.py](junction/transit_junction.py) | [1 of 11](../../Rule30/TransitJunctionState.lean "Rule30.TransitJunctionState") |
| [From stored data to the next gate](lag/README.md) | [transit_lag.py](lag/transit_lag.py) | [Open](../../Rule30/TransitLagRead.lean "Rule30.TransitLagRead") |
| [A physical XOR scan on an unbounded register](link/README.md) | [transit_link.py](link/transit_link.py) | [Open](../../Rule30/TransitLinkLimit.lean "Rule30.TransitLinkLimit") |
| [What failure would force on every register](multiple/README.md) | — | [1 of 5](../../Rule30/TransitMultiple.lean "Rule30.TransitMultiple") |
| [A write that becomes the next register's control](panel/README.md) | [transit_panel.py](panel/transit_panel.py) | [1 of 11](../../Rule30/TransitPanelMemory.lean "Rule30.TransitPanelMemory") |
| [Odd returns suffice for every finite action](parity/README.md) | — | [1 of 8](../../Rule30/TransitParity.lean "Rule30.TransitParity") |
| [A delayed bit controls a subtraction of any width](post/README.md) | [transit_post.py](post/transit_post.py) | [1 of 2](../../Rule30/TransitPostBinary.lean "Rule30.TransitPostBinary") |
| [Sixteen gates that issue a recurring memory command](relay/README.md) | [transit_relay.py](relay/transit_relay.py) | [1 of 2](../../Rule30/TransitRelayProgram.lean "Rule30.TransitRelayProgram") |
| [A recurring conditional write at every depth](ripple/README.md) | [transit_ripple.py](ripple/transit_ripple.py) | [Open](../../Rule30/TransitRippleFixed.lean "Rule30.TransitRippleFixed") |
| [A recurring chain of programmable pulse sources](router/README.md) | [transit_router.py](router/transit_router.py) | [1 of 5](../../Rule30/TransitRouterRoute.lean "Rule30.TransitRouterRoute") |
| [A programmable receiver for a live register](sense/README.md) | [transit_sense.py](sense/transit_sense.py) | [1 of 7](../../Rule30/TransitSenseGate.lean "Rule30.TransitSenseGate") |
| [One stationary column reads a growing counter](single/README.md) | [transit_single.py](single/transit_single.py) | [1 of 4](../../Rule30/WatchedSafe.lean "Rule30.WatchedSafe") |
| [A programmable pair with reusable storage](spool/README.md) | [transit_spool.py](spool/transit_spool.py) | [1 of 6](../../Rule30/TransitSpool.lean "Rule30.TransitSpool") |
| [Two written bits drive the next instruction](stream/README.md) | [transit_stream.py](stream/transit_stream.py) | [1 of 10](../../Rule30/TransitStreamMachine.lean "Rule30.TransitStreamMachine") |
| [Why the times of the readings matter](stride/README.md) | [transit_stride.py](stride/transit_stride.py) | [1 of 9](../../Rule30/TransitStrideWitness.lean "Rule30.TransitStrideWitness") |
| [Sixty-four ticks per recurring operation](study_return/README.md) | [transit_return.py](study_return/transit_return.py) · [transit_return_bound.py](study_return/transit_return_bound.py) | [1 of 9](../../Rule30/TransitReturnMinimum.lean "Rule30.TransitReturnMinimum") |
| [Two fresh inputs at every step of a nonlinear scan](sweep/README.md) | [transit_sweep.py](sweep/transit_sweep.py) | [1 of 2](../../Rule30/TransitSweepData.lean "Rule30.TransitSweepData") |
| [Three states describe period doubling](taps/README.md) | [transit_taps.py](taps/transit_taps.py) | [1 of 10](../../Rule30/TransitTapLaw.lean "Rule30.TransitTapLaw") |
| [Serial tests for two queue clock designs](timed/README.md) | [transit_timed.py](timed/transit_timed.py) | [1 of 8](../../Rule30/TransitTimedRay.lean "Rule30.TransitTimedRay") |
| [A phase decision becomes a working register bit](wake/README.md) | [transit_wake.py](wake/transit_wake.py) | [1 of 3](../../Rule30/TransitWakeExample.lean "Rule30.TransitWakeExample") |
| [How many controlled paths would suffice?](walk/README.md) | — | [1 of 3](../../Rule30/TransitWalk.lean "Rule30.TransitWalk") |
| [One receiver for arbitrarily late data](west/README.md) | [transit_west.py](west/transit_west.py) | [1 of 11](../../Rule30/TransitWestNand.lean "Rule30.TransitWestNand") |
