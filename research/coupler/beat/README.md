# A stationary one-cell detector with a recurring gate

The [ternary Wicket trace](../dual/README.md) `11020200111` can be rotated to
`02020011111`. Shorten the last run of ones to obtain `02020011`. This
shorter pulse has a periodic spatial extension and admits a precise
one-bit release test. The original eleven-tick pulse remains a separate
problem.

## Operating the gate

Let `B(i)` be bit `i mod 80` of `0xa29bac460f013fd922db`, least significant
bit first. Fix any site `a`. Start with `B(i−a)` for every `i ≤ a+2`.
All cells farther east are free. The clock alone is `B(i−a+10t)` at
time `t`. Its spatial period is 80, its temporal period is eight and
its sampled control is always high.

| Role | Site | Timing |
|---|---|---|
| Control | `a+3` | Look at ticks `8k` |
| Passive detector | `a−1` | Look for `00` on two consecutive ticks |

If the control is high, the entire western half through `a+2` returns
eight ticks later. If the first low occurs at tick `8k`, the **first**
`00` at the detector ends exactly at tick `8k+8`. Every first detector
report arises this way. No clock, counter or position tracking is
needed in the observer. The output is an ordinary Rule 30 column.

The first seven transitions of each prepared round leave the detector
on the clock trace regardless of the control. The eighth copies the
control exactly. The six-site proof admits each exterior bit
independently every tick. It therefore applies even when the eastern
continuation has its own dynamics.

## Causality and scope

In a separate diagnostic trajectory, changing only the first low to
high prevents every detector report through tick `8k+15`. Conversely,
forcing the control low after any number of high rounds makes the first
report exactly eight ticks later. Neither change is part of passive
operation. Periodic continuation supplies a genuine never-reporting
orbit.

The remaining task is to connect a running computation to the sampled
control, with a first low exactly for the desired event. This gate alone
does not establish such a coupling or universality.

## Verification

| Lean module | Result |
|---|---|
| [CouplerBeat](../../../Rule30/CouplerBeat.lean) | Periodic background and permanently silent detector |
| [CouplerBeatBand](../../../Rule30/CouplerBeatBand.lean) | Six-site closure, control copied, western half restored |
| [CouplerBeatResult](../../../Rule30/CouplerBeatResult.lean) | Exact first time and both directions of occurrence |
| [CouplerBeatVeto](../../../Rule30/CouplerBeatVeto.lean) | Single-site intervention controls |
| [CouplerBeatPulse](../../../Rule30/CouplerBeatPulse.lean) | Repeated ternary trace through every successful round |

`coupler_beat.py` reconstructs the ring by the ternary rule and uses
`orbits.sample` to check actual trajectories independently.

```sh
lake build Rule30.CouplerBeatPulse
python3 -m unittest discover -s tests -p 'test_coupler_beat.py'
```
