# Steering a fresh branch one tick before it fires

The [dual observer](../valve_dual/README.md) stores the two live
register predicates at the low and high sites of the leading
digit. A single physical intervention can reverse the receiving
conditional without changing its acceptance tick or the most recent
alarm. The observer can issue a warning one tick before this decision.

## Why the acceptance survives

Take the last six-site request of an instruction. Let W be its
protected width, i the next branch tap index and T the actual first
hit. At tick T−d toggle the cell on moving ray i and then let
ordinary Rule 30 evolve. Measured in the east-moving frame, the
rightmost difference stays on i. No difference travels more than
two sites west per tick. Tap positions decrease by at least one
site per index.

Whenever `2d+i < W`, all six requested cells at indices W to W+5
are outside the disturbance cone through T. The trailing clock at
W−1 uses only ticks strictly before T and is also unaffected. The
observations therefore give the same first hit, with every earlier
trial accounted for. At T the selected predicate is inverted and
all earlier taps, including the alarm, are unchanged. The choice
between a division and a copy flips even if both branch labels
coincide.

In namespace `Rule30.Two.Six.Valve.Dual.Pulse`, `any_delay` proves
the effect at every checkpoint n+1 with d ≤ n. The single flip
comes after discovery, operand preparation and all earlier writes.
`repeated` proves agreement of the two event-divider clocks and
their complete arrival schedule at checkpoint n+3 for d ≤ n+2.
These statements concern individual interventions on a correct
trajectory. They do not assume that the disturbed later log still
represents a legal counter state.

## Issuing the warning

For d = 1 the observer needs no date T. At each candidate tick it
uses the three current neighbors of each requested future cell.
The phase detector uses past and present inputs. With occurrence
dividers one additional three-cell neighborhood supplies the upcoming
clock symbol. `online` and `due_first` prove that the first warning
occurs exactly one tick before the original first hit and stays
unchanged under the edit. The counter branch itself uses the raw cell
produced by the next Rule 30 tick.

The external observer still performs the comparisons, timing, routing
and any deliberate intervention. The theorem gives a causal test for
the decision. It does not install that observer inside Rule 30.

## Replay

```sh
lake build Rule30.TwoSixValveDualPulsePredict
python -m unittest discover -s tests -p test_two_six_valve_dual_pulse.py
python -m research two_six_valve_dual_pulse
```

The last command runs a full DECX from zero with both outgoing
edges returning to that instruction. It batches the current
neighborhood calculations and compares the two final physical
ticks independently.

| Event | Tick |
| --- | ---: |
| Loader accepted | 25,269 |
| Last request opened | 471,429,869 |
| First warning | 521,850,548 |
| Next branch received | 521,850,549 |

Depths count west from the rightmost 1. A flip at depth 47 changes
the next mode from stay to half. The primary clock at 53 and targets
at 54, 58, 59, 61, 64 and 65 agree. Both reported alarms are 0.
This short run has sufficient physical separation even before the
uniform checkpoint bound applies.
