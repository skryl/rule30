# A running count controls many later operations

One [period-29 count](CARRIER29_COUNTER.md) can control an arbitrary number of independent operands. Every operand produces all 16 two-input Boolean functions in a patch just six rays wide and eight ticks long. One argument is its own literal bit. The other is a zero test of the live count.

This uses ordinary Rule 30, with a blank western background and a 35-cell eastern period. The installer copies each input to its own field, using only its literal value and slot index. Both the width and the time to the last scheduled patch are linear. The number of ones need never be calculated to choose these patches.

## Counters, writes and reuse

Start with arbitrary independent bits in 715-ray fields. Field m has entrance ray `n = 2 + 715m` and nominal start `t = 6 + 488m`. Ray r at tick t means the physical cell at `t − r`. Let H be the number of earlier ones. Its first pulse arrives 29H ticks after the nominal start.

* Each field has a fresh bit b. Its scheduled patch computes every Boolean function of `g = (H = 0)` and b. At `t + 156` ray `n + 230` is the cumulative nonzero flag `!g OR b`. The next field gets the count `H + b`.
* To keep H available, install each subsequent operand as a pair `(b, !b)`. A pair always occupies 1,430 rays and takes 1,005 ticks. Its one extra count is absorbed into this fixed schedule. With p preceding count fields, operand m uses `n = 2 + 715p + 1430m` and `t = 6 + 488p + 1005m`, independent of every input value.
* The same pair also computes the active column at `t + 29H` on those very rays. The nonzero cases therefore exhibit an enabled second action after the first observation. The extra measurement uses H as an external timing calculation. All nominal outputs have fixed, length-only addresses.

## Two causal experiments

```sh
python -m research.general.lamp_stop.carrier29_fan 0000 10 --raise-at 1
python -m research.general.lamp_stop.carrier29_fan 0000 10 --flip-xor 0
python -m unittest tests.python.general.test_lamp_stop_carrier29_fan
```

The ordinary run has four zero count inputs and two independent operands, one and zero. The first intervention raises just one genuine zero, on the second count field at its active age 156. Each output string below lists the sixteen truth-table results in opcode order.

| Run | Prefix nonzero flags | First scheduled patch | Second scheduled patch |
|---|---|---|---|
| Ordinary | 0000 | 0000000011111111 | 0011001100110011 |
| Raised zero | 0011 | 0000111100001111 | 0101010101010101 |
| Raised zero, 29 ticks later | | 0000000011111111 | 0011001100110011 |

The sampler captures the edited site before the flip, so the second flag itself still reads zero. The later flags and every later data patch see the change. In general, at any selected generated zero, the experiment shifts the downstream active time by exactly 29 and switches the control column at the original active times. It retains every subsequent operand.

The second intervention flips the XOR just after reading it. Ray `n + 60` carries the following four values.

| Age | Opcode | Ordinary | After the XOR edit |
|---:|---:|---|---|
| 43 | 6 | g XOR b | Changed after sampling |
| 44 | 5 | !g | g |
| 45 | 10 | g | !g |
| 48 | 7 | !(g AND b) | g AND b |

On this raw ray the changed bit persists for every later tick because its two eastern neighbors are unaffected. This is physical dependence on a previous output. It does not imply that the XOR alone determines the later function.

## All sixteen probes

Opcode k returns bit `g + 2b` of k, with bit zero least significant. The two rows below are the offsets from each operand's nominal start and entrance ray.

| k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Tick | 43 | 46 | 43 | 45 | 47 | 44 | 43 | 48 | 43 | 45 | 45 | 49 | 44 | 50 | 49 | 43 |
| Ray | 64 | 63 | 62 | 62 | 61 | 60 | 60 | 60 | 61 | 59 | 60 | 63 | 62 | 61 | 61 | 63 |

All probes exist simultaneously. Choosing which one to observe is external. The pulse continues unedited regardless of that choice. This is a reusable control over a finite list of fresh operands. A later unbounded loop that reloads previously written operands or issues new instructions based on them remains open.

## Verification

The small positive-delay case matters. When H equals one, the pulse may already be in the field at its nominal probe time. Lean checks each tap both at its active age and 29 ticks earlier. For H at least two, all nominal probes precede the pulse and follow the dormant clock.

* [Patch check](../../../Rule30/LampStopCarrier29FanCheck.lean) and [unbounded positive-delay split](../../../Rule30/LampStopCarrier29Fan.lean)
* [Paired operands](../../../Rule30/LampStopCarrier29FanStream.lean) and [unpaired running writes](../../../Rule30/LampStopCarrier29FanScan.lean)
* [Causal write to all future operands](../../../Rule30/LampStopCarrier29FanForce.lean) and [successive outputs on one ray](../../../Rule30/LampStopCarrier29FanChain.lean)
* [Replay](carrier29_fan.py) and [tests](../../../tests/python/general/test_lamp_stop_carrier29_fan.py)
