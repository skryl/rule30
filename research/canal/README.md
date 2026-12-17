# Generating and repairing relay chains

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [When can a relay station send a signal?](ancestry/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find CANAL_ANCESTRY
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [When can a relay station send a signal?](ancestry/README.md) | [canal_ancestry.py](ancestry/canal_ancestry.py) | [1 of 7](../../Rule30/QueueVetoFive.lean "Rule30.QueueVetoFive") |
| [An eight-tick warning at an intact station](ancestry_eight/README.md) | [canal_ancestry_chart.py](ancestry_eight/canal_ancestry_chart.py) | [1 of 6](../../Rule30/CanalAncestryEightFace.lean "Rule30.CanalAncestryEightFace") |
| [How late can a relay produce an exact majority vote?](ballot/README.md) | [canal_ballot.py](ballot/canal_ballot.py) | [Open](../../Rule30/CanalBallotSupply.lean "Rule30.CanalBallotSupply") |
| [A generated tape crosses arbitrarily many relay stations](ballot_gate/README.md) | [canal_ballot_gate.py](ballot_gate/canal_ballot_gate.py) | [1 of 8](../../Rule30/CanalBallotGateCycle.lean "Rule30.CanalBallotGateCycle") |
| [An autonomous source for two repair ports](ballot_junction/README.md) | [canal_ballot_junction.py](ballot_junction/canal_ballot_junction.py) | [Open](../../Rule30/CanalBallotJunctionSeriesClock.lean "Rule30.CanalBallotJunctionSeriesClock") |
| [Two natural contacts on the same clock cell](ballot_latch/README.md) | [canal_ballot_latch.py](ballot_latch/canal_ballot_latch.py) | [Open](../../Rule30/CanalBallotLatchTag.lean "Rule30.CanalBallotLatchTag") |
| [A generated head with a separately retained zero](ballot_pending/README.md) | [canal_ballot_pending.py](ballot_pending/canal_ballot_pending.py) | [Open](../../Rule30/CanalBallotPendingTag.lean "Rule30.CanalBallotPendingTag") |
| [A generated head and an independently editable retained symbol](ballot_release/README.md) | [canal_ballot_release.py](ballot_release/canal_ballot_release.py) | [Open](../../Rule30/CanalBallotReleaseSlotAlarm.lean "Rule30.CanalBallotReleaseSlotAlarm") |
| [Reusing a generated pair of cyclic-tag ports](ballot_repair/README.md) | [canal_ballot_repair.py](ballot_repair/canal_ballot_repair.py) | [Open](../../Rule30/CanalBallotRepairClock.lean "Rule30.CanalBallotRepairClock") |
| [How much of a generated signal must remain protected?](ballot_screen/README.md) | [canal_ballot_screen.py](ballot_screen/canal_ballot_screen.py) | [1 of 6](../../Rule30/CanalBallotScreen.lean "Rule30.CanalBallotScreen") |
| [Three consecutive generated tapes](ballot_three/README.md) | [canal_ballot_three.py](ballot_three/canal_ballot_three.py) | [Open](../../Rule30/CanalBallotThreeTag.lean "Rule30.CanalBallotThreeTag") |
| [Two generated queue decisions arrive at fixed sites](ballot_train/README.md) | [canal_ballot_train.py](ballot_train/canal_ballot_train.py) | [1 of 7](../../Rule30/CanalBallotTrainTag.lean "Rule30.CanalBallotTrainTag") |
| [Three fresh relay links every sixteen ticks](climb/README.md) | [canal_climb.py](climb/canal_climb.py) | [1 of 5](../../Rule30/CanalClimbSupply.lean "Rule30.CanalClimbSupply") |
| [Choosing the return time while links are built](climb_choice/README.md) | [canal_climb_choice.py](climb_choice/canal_climb_choice.py) | [1 of 5](../../Rule30/CanalClimbBoard.lean "Rule30.CanalClimbBoard") |
| [How much time does a fast relay repair need?](climb_cut/README.md) | [canal_climb_cut.py](climb_cut/canal_climb_cut.py) | [1 of 5](../../Rule30/CanalClimbFace.lean "Rule30.CanalClimbFace") |
| [A repeating relay with a stationary alarm](climb_relay/README.md) | [canal_climb_relay.py](climb_relay/canal_climb_relay.py) | [1 of 6](../../Rule30/CanalClimbRelayTable.lean "Rule30.CanalClimbRelayTable") |
| [One input bit sends a packet across 3n freshly built links](climb_return/README.md) | [canal_climb_return.py](climb_return/canal_climb_return.py) | [1 of 4](../../Rule30/CanalClimbClock.lean "Rule30.CanalClimbClock") |
| [Four independent timing inputs on one clock strip](climb_rush/README.md) | [canal_climb_rush.py](climb_rush/canal_climb_rush.py) | [1 of 5](../../Rule30/CanalClimbRushLast.lean "Rule30.CanalClimbRushLast") |
| [A spare cell protects a signal in flight](spare/README.md) | [canal_spare.py](spare/canal_spare.py) | [1 of 4](../../Rule30/CanalSpareResult.lean "Rule30.CanalSpareResult") |
| [A four-site relay sender rejects exactly 0001](wedge/README.md) | [canal_wedge.py](wedge/canal_wedge.py) | [1 of 3](../../Rule30/CanalWedgeGate.lean "Rule30.CanalWedgeGate") |
| [All four-bit inputs from a two-rule cyclic tag program](wedge_drain/README.md) | [canal_wedge_drain.py](wedge_drain/canal_wedge_drain.py) | [1 of 5](../../Rule30/CanalWedgeSource.lean "Rule30.CanalWedgeSource") |
