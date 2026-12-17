# One column changes two returning Bobbin queues

On [the half-adder](../conjoin_half/README.md) the inputs
00, 10 and 01 leave a live sum bit s. It is at site 76 at every date
`288134 + 169672 n`. The two queue cycles are distinct and both keep
rewriting their own data. No changes are required for recurrence.

At any such date compare a run with an optional toggle on site 76
and an optional second toggle at the **same site three ticks later**.
The first pulse inverts s. Three ticks later the new bit has moved
to 75. The second pulse sets site 76 from low to high. The resulting
pair determines two actual queue writes.

| Pair on sites 75 and 76 | Appendant at next head | Appendant one head later | Outcome |
|---|---|---|---|
| 00 | empty | empty | Return with 0 |
| 10 | 01000 | empty | Return with 1 |
| 01 | empty | 0 | Drain to empty |
| 11 | empty | empty | Return with 0 |

A late pulse alone thus switches the live 1 cycle to 0 but ends the
live 0 cycle. Two such pulses a cycle apart suffice to end the 1 cycle.
These are causal comparisons made at generated cells. The infinite
unedited orbit has no pulse schedule. The construction remains bounded
to the queue family in the half-adder calculation.

[Pulse](../../../Rule30/TagRelayApexConjoinHalfPulse.lean) checks the 11 outcome.
[Run](../../../Rule30/TagRelayApexConjoinHalfPulseRun.lean) supplies
`Half.Pulse.dispatch`, `again`, `untouched`, `early`, `late`, `later`
and `last`. The latter uses the same unclocked empty beacon from the
return to the ten-command boundary. The test below checks the eight
pulse combinations at the actual landing with a nonempty western
continuation, using ordinary scalar Rule 30.

```sh
python3 -m unittest discover -s tests -p test_tag_relay_apex_conjoin_pulse.py
```
