# A rear zero test controls a preserved front count

A [467-ray transfer](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearWire.lean)
lets one end of a train control arithmetic on the other. The front
supplies the entire magnitude `I`. The rear supplies the bit `b = [J ≠ 0]`.
The old front marker can be either value. The single rear test replaces
that marker and leaves the front count intact.

[Counter proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearCounter.lean) ·
[Independent inputs](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearGrid.lean) ·
[Replay](bobbin_relay_rail_twin_gated_rear.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_rear.py) ·
[Signed commands](TWIN_GATED_RUN.md)

## What runs

The same Rule 30 orbit continues through the chosen stream of
[commands](TWIN_GATED.md). Let `r = 0` be the first command. A low at a
debit means that the attempted subtraction would go below zero.

| Stream | Count before command r | First low |
| --- | --- | --- |
| Repeat 11, rear zero | I + r | Never |
| Repeat 11, rear nonzero | I − r | r = I |
| 10 then repeat 00 | I initially, then I − b forever if I ≥ b | Only at r = 0 if I < b |
| 10 then repeat 11 | I initially, then I − b − (r − 1) | r + b = I + 1 |

The first 10 spends one pulse only if the rear is nonzero. It sets the
marker to one in both branches. The 00 loop keeps the result available
on every visit. Choosing the 11 loop instead counts down from that
modified value. The statements stop at the first failed debit.

The [stream theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearRun.lean)
covers arbitrary legal command prefixes. Every debit uses exactly one
ordinary cell at a predetermined time and site.

```text
tick  1704 + 1365r
site  −253 − 593r
```

The first debit is 1,350 ticks after the initial count read at tick 354.
Relative to the first command, its sample ray is `1957 + 1958r`.
Subtracting this ray from the tick gives the site above. The line is
independent of both operands and the commands. It moves west. The
optional full count readout follows successive 15-tick pulses and takes
longer for a larger count. Neither measurement updates the automaton.

## Where the bit comes from

At tick 24 the reference cut carries a forward train of length `I`
and an inverse train of length `J`. The input relation includes the
markers at both ends. For each operand pair the [encoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearSource.lean)
uses finitely many inverse scans of a finite eastern prefix.
The same 91-ray stem is required on the reference row in both branches.

The [stem proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRear.lean)
forces the raw initial cell at site 377 to equal `b`. All cells from
site 376 westward are shared for a fixed command stream. At tick one
the cells at sites 377 and 376 read `b, 1−b`. The next 23 ticks produce
one of two 376-ray words and leave an arbitrary common continuation.
[Four checked paths](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearPath.lean)
cover both old markers and both branches. At the new cut, 22 extra
pulses move the read time by 330 ticks. This leaves exactly `I` pulses
and the new marker `b`. These facts include both zero counts.

For the [grid](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearGrid.lean),
choose any `0 ≤ i,j ≤ N`. The physical counts are
`I = 8250N + 220i + 67` and `J = 110j`. The encoder uses
`15i + 40(N−j)` first records, a turn and `11(N−i) + 33j` second
records. It uses the same inverse phase `15(1210N+10)+24` for the
entire square. Thus changing only the rear operand keeps the front
count fixed. The [exterior proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedRearWest.lean)
gives the same western phase for every operand. A repeated command
has period 1,958 starting at site 0. For a leading 10 followed by
a repeated command this period starts at site −1,958. The far eastern
tail is all zero.

## Independent replay

A shorter family has `I = 154k + 67` and `J` equal to zero or `k`.
The replay checks both input trains, including an inverse diagnostic at
tick 24. It reads the contact, the arithmetic results and the alarm
directly from forward Rule 30. In six AVX-512 runs with `k = 1`, each
alarm trace contained 223 samples.

| Mode | J | First four counts | First low at tick and site |
| --- | --- | --- | --- |
| direction | 0 | 221, 222, 223, 224 | None observed |
| direction | 1 | 221, 220, 219, 218 | 303369, −131306 |
| retain | 0 | 221, 221, 221, 221 | None observed |
| retain | 1 | 221, 220, 220, 220 | None observed |
| spend | 0 | 221, 221, 220, 219 | 304734, −131899 |
| spend | 1 | 221, 220, 219, 218 | 303369, −131306 |

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_rear 1 1 --mode retain --tests 223
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_rear
lake build Rule30.BobbinRelayRailTwinStageTurnGatedRearGrid
```

The finite runs check the implementation. The Lean proofs establish
the unlimited readbacks, the first-low criterion and the silent cases.

## Remaining gap

The rear predicate is present in the initial contact as a consequence
of preparing the two-ended train. No external test supplies it during
execution. The proof consumes this predicate once. It gives no
representation of the entire rear magnitude after the transfer, no
restored rear test for the next command and no feedback from the debit
sample. An arbitrary command stream is an assumption of the generic
composition theorem. The concrete families above use finite patches
and fixed periodic stock. This is conditional counter arithmetic.
Universality remains open.
