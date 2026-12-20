# Three reused pins and an unbounded chain of carries

One Rule 30 orbit subtracts one modulo eight every 272 ticks.
The arithmetic uses three changing cells in an 18-cell strip. The
strip moves one site to the right per tick. Its neighboring rays
supply infinitely many additional digits on progressively slower
schedules. The initial row can be fixed, blank on the west and
periodic on the east. No width or run length is supplied to it.

Two other inputs end the repeated operation with a hold.

* Clear one bit at address `4*k` in the periodic tape. The first
  terminal report occurs after `135*k` arithmetic steps.
* Install two words A and B of length n, a request at `4*d` and
  a payload bit c. The orbit computes the terminal step
  `K = 135*d + Hamming(A,B)`. This installation is blank at both ends.

These are alternative installations. The calculated hold is a
**moving local output**. It makes no claim of a fixed-site alarm,
a stop of the Rule 30 evolution or a universal program.

## Observe the three changing sites

A ray j at tick t means physical site `j+t`. In the perpetual
installation the port ray J is −57,928 and the first epoch D is
55,318. In the word installation, use the [countdown](EPOCH.md)
time D and `J = −3533−5511*(11*n+1)`. Let `T = D+272*m` and
`s = J+T−1`.

| Tick | Physical site | Bit |
| --- | --- | --- |
| T | s+2 | Busy, equal to `m<K` or always 1 |
| T | s−17 | Z, the high data bit |
| T | s−16 | Q, the low data bit |
| T | s−13 | G, the command |
| T+16 | s | Computed Q′ |
| T+17 | s | Computed Z′ |

The complete 18-site word at T, westernmost bit least significant,
is `0x29f00 + Z + 2*Q + 16*G`. While busy, its update is

```text
Q′ = Q XOR G
Z′ = Z XOR (G AND NOT Q)
G′ = NOT G
```

[The cycle proof](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotor.lean)
checks that the *entire* word at T+272 has the same format with
these new values. The number `4*Z+2*Q+(1−G)` decreases by one
modulo eight. At m=K the reports at s instead give Q and Z
unchanged. A separate payload is still available at T+14.

[One-site interventions](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorEdit.lean)
test that these reports feed storage. Flipping Z′ after the T+17
sample changes only the stored high bit next epoch. Flipping Q′
after T+16 changes the next stored Q and, if the command was zero,
also Z. Flipping G at T changes the command used immediately.
Each altered state gives the starting point for every subsequent
update while the countdown and its terminal packet stay unchanged.
The interventions are separate experiments.

For A=`10`, B=`01`, d=0 and initial value 6, two unequal
positions buy two arithmetic updates. The first idle report is on
epoch 2 even though G there is one.

| T | Value | G | Busy | Z′Q′ |
| --- | ---: | ---: | ---: | --- |
| 108,792 | 6 | 1 | 1 | 10 |
| 109,064 | 5 | 0 | 1 | 10 |
| 109,336 | 4 | 1 | 0 | 10 |

## Higher stages on the same run

Number the western rays from the port, starting with 0 at J−1.
For each i, let `d_i` be the first such index whose bit differs
between epochs 0 and `2^i` of the corresponding perpetual evolution.
A westward high against blank stock guarantees such a difference.
One does not have to install those indices.

The moving-frame update at index p is its own bit XOR the OR of
the two neighbors toward the port. A first difference at p therefore
survives any number of updates with common eastern inputs. The
periodic boundary starts each 272-tick step in the same phase.
Consequently **for every starting epoch m**, ray `J−1−d_i` has
the complementary bit at epoch `m+2^i`, and every smaller index
agrees. The tap indices increase strictly. The first three are
13, 16 and 17, exactly G, Q and Z. An AVX-512 replay through epoch
1,024 with initial value 7 found

```
13  16  17  20  22  24  28  29  32  33  41
```

A fixed sampling cadence shows one raw toggle per stage. Reading n
stages *simultaneously* as an ordinary binary number requires the
external decoder in `Tower.On.count`. Higher taps can change between
their designated samples.

Two causal checks work at arbitrary stage i. The normal destination
at `d_(i+1)` toggles after two intervals of `2^i` epochs.

1. Restore only the intermediate rays `[d_i,d_(i+1))` from the
   preceding phase at the halfway point. The destination is untouched
   then and holds at the end. For Q→Z this changes a single site.
2. On the unmodified orbit find the last tick before observation at
   which the destination's second eastern neighbor is zero. Such a
   tick must exist, since toggling at every tick would restore the
   original bit over an even duration. Flip just its first eastern
   neighbor there. The next update changes, then the second neighbor
   masks the changed bit through the observation. The final carry is
   again cancelled. Choosing the diagnostic tick uses a replay.

This verifies causal influence on arbitrarily high digits. No
instruction yet uses the upper result to redirect the lower command
or make an unbounded sequence of independent program choices.

## Proofs and replay

* [Finite loader](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorLoad.lean)
  and [one-site deadline or perpetual program](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorOpen.lean)
* [Tower](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorTower.lean)
  and [identification of the three pins](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorPins.lean)
* [Band restoration](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorCarry.lean)
  and [single neighboring site](../../../Rule30/GridRevisitPhaseForkWakeSubtractHoldEpochRotorAdjacent.lean)

```sh
make orbit_fast
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor 6 --words 10 01 --payload 1
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor 7 --last 16
python -m research.general.grid_revisit.grid_revisit_phase_fork_wake_subtract_epoch_rotor 7 --last 16 --adjacent 0 3
python -m unittest discover -s tests/python/general -p 'test_grid_revisit_phase_fork_wake_subtract_epoch_rotor.py'
```

The last two replays differ by one edit at site 1,719 after tick
59,669. At 59,670 the first five observed stages change from
`01111` to `01110`. The three arithmetic pins agree.

A [four-bit extension](ROTOR_GATE.md) now makes the running low
register's zero flag control another operand and an underflow marker.
The marker follows the register, one site to the right per tick.
