# Reading a recurring decision at one fixed site

Read site 1 at every tick. In chronological order the pattern is
`10101010010?0?0010`. Each question mark accepts either bit. An
[18-tick trace](../../../Rule30/LampColumnTest.lean) starts exactly
when the [spatial detector](../lamp_relay/README.md) reports on the
prepared family. The [equivalence](../../../Rule30/LampColumnProof.lean)
includes startup, both polarities, arbitrary distance and arbitrary suffix.

A [25-state listener](../../../Rule30/LampColumnListener.lean) starts
in state zero at any tick. Reaching state 24 announces a match that
began 17 ticks earlier. Two listeners agree once the later listener
has seen a complete window. The [result](../../../Rule30/LampColumnResult.lean)
also links a report to a register decision 25 ticks earlier and a
[newly written bit](../lamp_spine/README.md) nine ticks earlier.

The listener needs no clock or queue interpreter. The decision recurs
while the processor is active. An exact terminal signal remains open.

```sh
lake build Rule30.LampColumnResult
```
