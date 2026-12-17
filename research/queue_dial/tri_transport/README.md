# Transport of the three generated symbols

[Dial Tri](../tri/README.md) places three independently generated Queue
symbols on a physical majority gate. Each symbol has a precise causal
meaning **under the original clock**. We can compare alternative writes
without recalibrating its table, period, initial age or addresses.

Hold any one of the eight initial boards fixed. From command 2 through
command 9, each of the eight source words has valid launches on the same
clock. Their times are the ordinary Binary ages minus the fixed initial
age. From commands 2 through 8, each transition has its unique correct
positive duration.

Consider changing one symbol at the end of the command pair that
generated it. The first difference is on the same physical ray at
the generation and the majority gate.

| Changed symbol | First comparison | Queue rank | Intervening commands to launch 8 |
| --- | ---: | ---: | ---: |
| c | 2 | 9 | 6 |
| !b | 5 | 14 | 3 |
| !a | 8 | 17 | 0 |

The two age sequences differ by exactly 2^rank strobes at both
comparisons and every command in between. Consequently the delay to command 8 is the same on both
branches. The highest differing cell moves one site to the right on
each ordinary Rule 30 tick. This persists for **any** row that parses
as the alternate generated word with the correct fixed eastern
exterior, regardless of lower cells outside its parsed band.

An alternative tape on a fixed clock is a diagnostic comparison.
It establishes which physical ray must flip. Cells farther west may
also change. This result does not identify the other tape with the
actual execution from initialization, or prove that its westbound
packet will be selected. The separate single-site edits in
[Dial Tri](../tri/README.md) are made at the contact itself.

* [Slots](../../../Rule30/QueueDialTriSlots.lean) proves parsing, state and
  transition timing across all eight clocks and eight variants.
* [Transport](../../../Rule30/QueueDialTriTransport.lean) proves the physical
  propagation and the stronger statement for arbitrary parsed rows.

```sh
lake build Rule30.QueueDialTriTransport
python3 -m unittest discover -s tests -p 'test_queue_dial_tri_transport.py'
```
