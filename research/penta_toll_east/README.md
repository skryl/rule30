# Eastern inputs and repeated queue pickups

[All topics](../README.md) · [Lean proofs](../../Rule30/README.md) · [Build guide](../../guide/build.md)

**First study** [An eastern input can reopen a receiver on every turn](overview/README.md)

The Lean link opens the first file the note cites. To list all cited files,
Python imports and matching tests, look up a study ID, folder or script name.

```sh
python3 -m research.catalog --find PENTA_TOLL_EAST
```

| Study | Scripts | Lean files |
| --- | --- | --- |
| [Two adjacent eastern sites write to a stationary head](duet/README.md) | [penta_toll_east_duet.py](duet/penta_toll_east_duet.py) | [1 of 5](../../Rule30/PentaTollEastDuetTurn.lean "Rule30.PentaTollEastDuetTurn") |
| [An eastern input can reopen a receiver on every turn](overview/README.md) | [penta_toll_east.py](overview/penta_toll_east.py) | [1 of 8](../../Rule30/PentaTollEastRepeat.lean "Rule30.PentaTollEastRepeat") |
| [Four possible inputs from the east on a single clock](quartet/README.md) | [penta_toll_east_quartet.py](quartet/penta_toll_east_quartet.py) | [1 of 5](../../Rule30/PentaTollEastQuartetTurn.lean "Rule30.PentaTollEastQuartetTurn") |
| [A recurring Rule 30 receiver with an all-tick test](strike_grid/README.md) | [penta_toll_east_strike_grid.py](strike_grid/penta_toll_east_strike_grid.py) | [1 of 9](../../Rule30/PentaTollEastStrikeGridInstall.lean "Rule30.PentaTollEastStrikeGridInstall") |
| [An append that survives arbitrarily many removals](strike_grid_append/README.md) | [penta_toll_east_strike_grid_append.py](strike_grid_append/penta_toll_east_strike_grid_append.py) | [1 of 11](../../Rule30/PentaTollEastStrikeGridFifoAppendControl.lean "Rule30.PentaTollEastStrikeGridFifoAppendControl") |
| [A physical write behind a generated pair](strike_grid_block/README.md) | [penta_toll_east_strike_grid_block.py](strike_grid_block/penta_toll_east_strike_grid_block.py) | [1 of 3](../../Rule30/PentaTollEastStrikeGridFifoBlockControl.lean "Rule30.PentaTollEastStrikeGridFifoBlockControl") |
| [A live receiver and an eight-rule queue on one orbit](strike_grid_cadence/README.md) | [penta_toll_east_strike_grid_cadence.py](strike_grid_cadence/penta_toll_east_strike_grid_cadence.py) | [1 of 21](../../Rule30/PentaTollEastStrikeGridFifoCadenceHandoff.lean "Rule30.PentaTollEastStrikeGridFifoCadenceHandoff") |
| [Every input to the two-rule cyclic tag receiver](strike_grid_cyclic/README.md) | — | [1 of 5](../../Rule30/PentaTollEastStrikeGridFifoCyclicSimulation.lean "Rule30.PentaTollEastStrikeGridFifoCyclicSimulation") |
| [One causal cell on the universal eight-phase queue](strike_grid_drop/README.md) | [penta_toll_east_strike_grid_drop.py](strike_grid_drop/penta_toll_east_strike_grid_drop.py) | [1 of 15](../../Rule30/PentaTollEastStrikeGridFifoCadenceDropDecode.lean "Rule30.PentaTollEastStrikeGridFifoCadenceDropDecode") |
| [Two live answers in one packet](strike_grid_dual/README.md) | [penta_toll_east_strike_grid_dual.py](strike_grid_dual/penta_toll_east_strike_grid_dual.py) | [1 of 4](../../Rule30/PentaTollEastStrikeGridFifoDualControl.lean "Rule30.PentaTollEastStrikeGridFifoDualControl") |
| [Immediate and arbitrarily late reports from a recurring receiver](strike_grid_echo/README.md) | [penta_toll_east_strike_grid_echo.py](strike_grid_echo/penta_toll_east_strike_grid_echo.py) | [1 of 8](../../Rule30/PentaTollEastStrikeGridFifoEchoPrompt.lean "Rule30.PentaTollEastStrikeGridFifoEchoPrompt") |
| [A recurring signal strictly after a bounded queue empties](strike_grid_fifo/README.md) | [penta_toll_east_strike_grid_fifo.py](strike_grid_fifo/penta_toll_east_strike_grid_fifo.py) | [1 of 19](../../Rule30/PentaTollEastStrikeGridFifoDrain.lean "Rule30.PentaTollEastStrikeGridFifoDrain") |
| [A mixed, growing cyclic tag tape with a fixed spatial alarm](strike_grid_growth/README.md) | [penta_toll_east_strike_grid_growth.py](strike_grid_growth/penta_toll_east_strike_grid_growth.py) | [1 of 10](../../Rule30/PentaTollEastStrikeGridFifoGrowth.lean "Rule30.PentaTollEastStrikeGridFifoGrowth") |
| [A recurring detector that remembers a previous signal](strike_grid_memory/README.md) | [penta_toll_east_strike_grid_memory.py](strike_grid_memory/penta_toll_east_strike_grid_memory.py) | [1 of 9](../../Rule30/PentaTollEastStrikeGridMemory.lean "Rule30.PentaTollEastStrikeGridMemory") |
| [A monotone one-cell reader for the original universal queue](strike_grid_needle/README.md) | [penta_toll_east_strike_grid_needle.py](strike_grid_needle/penta_toll_east_strike_grid_needle.py) | [1 of 14](../../Rule30/PentaTollEastStrikeGridFifoCadenceDecode.lean "Rule30.PentaTollEastStrikeGridFifoCadenceDecode") |
| [Two noncommuting appendants with a fixed Rule 30 alarm](strike_grid_order/README.md) | [penta_toll_east_strike_grid_order.py](strike_grid_order/penta_toll_east_strike_grid_order.py) | [1 of 14](../../Rule30/PentaTollEastStrikeGridFifoOrder.lean "Rule30.PentaTollEastStrikeGridFifoOrder") |
| [A two-cell grant and an interrupted heartbeat](strike_grid_paired/README.md) | — | [1 of 6](../../Rule30/PentaTollEastStrikeGridPaired.lean "Rule30.PentaTollEastStrikeGridPaired") |
| [One-cell recording of the universal queue](strike_grid_path/README.md) | [penta_toll_east_strike_grid_path.py](strike_grid_path/penta_toll_east_strike_grid_path.py) | [1 of 16](../../Rule30/PentaTollEastStrikeGridFifoCadenceSync.lean "Rule30.PentaTollEastStrikeGridFifoCadenceSync") |
| [Stored results choose the next physical read](strike_grid_relay/README.md) | [penta_toll_east_strike_grid_relay.py](strike_grid_relay/penta_toll_east_strike_grid_relay.py) | [1 of 4](../../Rule30/PentaTollEastStrikeGridFifoRelayControl.lean "Rule30.PentaTollEastStrikeGridFifoRelayControl") |
| [Growing serial words and a recurring alarm](strike_grid_serial/README.md) | [penta_toll_east_strike_grid_serial.py](strike_grid_serial/penta_toll_east_strike_grid_serial.py) | [1 of 15](../../Rule30/PentaTollEastStrikeGridFifoSerial.lean "Rule30.PentaTollEastStrikeGridFifoSerial") |
| [A generated pair writes a new symbol](strike_grid_write/README.md) | [penta_toll_east_strike_grid_write.py](strike_grid_write/penta_toll_east_strike_grid_write.py) | [1 of 4](../../Rule30/PentaTollEastStrikeGridFifoOverwrite.lean "Rule30.PentaTollEastStrikeGridFifoOverwrite") |
| [A physical input from the east reaches an alarm](strike_port/README.md) | [penta_toll_east_strike_port.py](strike_port/penta_toll_east_strike_port.py) | [1 of 4](../../Rule30/PentaTollEastStrikePortInstall.lean "Rule30.PentaTollEastStrikePortInstall") |
