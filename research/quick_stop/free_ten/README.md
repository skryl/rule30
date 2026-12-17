# Reverse a single sample of the site 3 clock

Use the [period-11 receiver](../free/README.md) with sites 1 through 20
initially packed as `0xa5a8e`. The eastern continuation is arbitrary.
Pick a trial k whose predecessors all missed. Compare the ordinary
orbit with a second run in which **one cell, site 10, is inverted at
tick 11k**. Both evolve by ordinary Rule 30 thereafter.

The site 3 traces agree through tick 11k + 31. At **11k + 32** they
show opposite bits.

| Ordinary choice at the trial | Ordinary bit | Edited bit | First edited break, in ticks from the edit |
| --- | --- | --- | --- |
| Miss | 0 | 1 | 32 |
| Slow issue at initialization | 0 | 1 | 32 |
| Fast issue | 1 | 0 | 54, 76 or 98 |

A [return restriction](../free_map/README.md) rules out slow issues
after the first trial. Thus a single edit on **any** permanently
waiting run breaks its rhythm exactly 32 ticks later. At any first
issue after a miss, the same edit postpones the break by 22, 44 or
66 ticks. Each possibility is realized even with the intervention
on the second trial.

| Initial integer in sites 21 through 30, blank farther east | Ordinary first break | Edited first break |
| ---: | ---: | ---: |
| 30 | 43 | 65 |
| 9 | 43 | 87 |
| 242 | 43 | 109 |

The edited first break is the only occurrence of the temporal
word `11101` at site 3 and the only occurrence of the spatial
word `11011` at sites 0 through 4. Both words end or appear on
the very same tick. Every subsequent 45-sample window at site 3
contains a discrepancy eleven ticks apart.

## Why the signal reverses

Changing site 10 preserves the six-cell entrance. The five-cell
tests at sites 7 through 11 now read **2, 20, 18** on a miss or
slow issue and **2, 20, 2** on a fast issue. Sites are packed
low to high. Only 18 is a hit. In the fast case a second finite
cover proves that the edited five-cell test must hit for the first
time at offset 44, 66 or 88. Site 3 responds ten ticks later.
The covers allow both possible next eastern bits at every step.

This is a **single intervention** experiment. Its timing is chosen
externally. It does not supply a mechanism in the ordinary orbit
that writes to site 10 at a selected date.

## Checks

The Lean entry point is [QuickStopFreeTenSharp.lean](../../../Rule30/QuickStopFreeTenSharp.lean).
In `Rule30.Quick.Stop.Free.Port.Map.Ten`, see `one` for the changed
cell, `trials` and `bounded` for the two covers, `crossover` for
the first discrepancy, `permanent`, `missed` and `postpone` for
the three applications, and `sharp` for the three examples.

```sh
python -m research quick_stop_free_ten --validate
python -m research quick_stop_free_ten --neutral --trial 500
python -m research quick_stop_free_ten --seed 0xf2a5a8e --trial 1
python -m unittest discover -s tests -p 'test_quick_stop_free_ten.py'
```

The default input issues on trial 123. The comparison shows the
ordinary high at tick 1385 and an edited break at tick 1407.
Choosing trial 500 on the neutral seed gives an edited break at
5532. The script reconstructs the Lean tables with `--validate`
and checks both clocks and both words on exact finite cones.
