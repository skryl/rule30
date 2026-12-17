# A pending alarm and a damaged packet on the same orbit

Use the [cyclic counter](../../hidden_tile/holly_apex_retry/README.md) with two
independent sequences of faults. Each visit lasts L = 541,678 ticks.
Neither sequence enters the initial program. A diagnostic run can
force either of these cells low, both, or neither.

| Offset | Site | Effect on a genuine attempt |
|---:|---:|---|
| 2,066 | −876 | Clear the first high of the emitted 0110 on −877 through −874. The word becomes 0010. The same state transition still runs. |
| 541,271 | +175 | Suppress a pending phase-five return. The register holds the empty queue in phase three and can emit again on its next transition. |

The first edit operates on an existing packet. The second operates
before the next packet is produced. In particular, recovering a damaged
packet cannot compensate for the absence of any enabled launch.

## What the station can recover

The station samples only **site −884** and slides one tick at a time.
It uses the [two signatures](../loss_detect/README.md) with
372 extra high samples per signature. The dense and sparse tests agree.
Report times denote window starts. Both windows finish by offset
149,077 of a successful visit.

* An intact 0110 gives a match starting at 2,109. A damaged 0010 gives
  a match at 2,104. Ordinary traffic gives neither.
* The union aligns both reports to 2,104, even if **every** emitted
  0110 loses its first high.
* For the all-open decrement/increment loop with initial value zero,
  clear +175 on p visits starting with visit 12. Then damage the first
  q emitted packets. The combined receiver first matches at
  L(13 + p) + 2,104. The intact-only receiver first matches at
  L(13 + p + q) + 2,109. Both formulas allow p and q to be zero.
  Values 1 through 11 remain silent under every such intervention.

The [counter proof](../../../Rule30/TagRelayApexBridgeFaultCounter.lean) gives
one pair of periodic exterior backgrounds for the whole script, before
choosing any of its 14 starting words or either sequence of faults.
If enabled launches survive the late faults arbitrarily far into the
future, a combined report exists beyond every cutoff exactly when the
cyclic tag queue empties. [Exact timing](../../../Rule30/TagRelayApexBridgeFaultRetry.lean)
specializes this to the loop. This counter has bounded queue length.

## Why the late fault still works

[Cross and the moving store](../../../Rule30/TagRelayApexBridgeFault.lean)
decode the original message after the early loss. [The sensor](../../../Rule30/TagRelayApexBridgeFaultRail.lean)
agrees again after 96 ticks. Across any sequence of compiled
sixteen-state tables, compare against the same late faults with the
early faults disabled. The [full comparison](../../../Rule30/TagRelayApexBridgeFaultRun.lean)
has exactly [19 unequal readings](../../../Rule30/TagRelayApexBridgeFaultColumn.lean)
per hit on phase five, from offsets 2,102 through 2,147. The sensor
agrees at every other tick, including all future visits.

The [late intervention](../../../Rule30/TagRelayApexBridgeFaultDual.lean)
still reaches exactly the same four-bit store after the early fault.
[The evolution law](../../../Rule30/TagRelayApexBridgeFaultEdit.lean) takes
one ordinary Rule 30 step before each possible clear. It proves
the four packet cells immediately before and after the change.
[The detector proof](../../../Rule30/TagRelayApexBridgeFaultDetect.lean)
includes windows crossing either fault or a visit boundary.

## Physical examples

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_bridge_fault
python3 -m research tag_relay_apex_bridge_fault --counter
APEX_DUAL_FULL=1 python3 -m unittest tests.python.tag_relay_apex.test_tag_relay_apex_bridge_fault
```

The first pair of 690,756-tick runs applies the late fault to a constant
table returning phase five. One run also clears the earlier 0110. Both
return in phase three, with exactly 19 sensor differences.

The second pair starts at the last decrement pop of the
[all-open example](../../hidden_tile/holly_apex_clear/README.md), with the same
western tape throughout. Force +175 low in local visit 0 and −876 low
in local visit 2. Each replay checks 1,774,112 consecutive readings.

| Initial value | Raw phases | Damaged start | Intact start |
|---:|---|---:|---:|
| 0 | 9, 3, 5, 5 | 1,085,460 | 1,627,143 |
| 4 | 11, 15, 4, 2 | none | none |

Raw phases here are physical register indices. The display decoder maps
phase five to the alarm label 15. At visit 2 on the quiet input the
target cell is already low. The simulator leaves it unchanged and
verifies the actual pre-edit packet on both inputs.
