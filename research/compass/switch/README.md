# A signed counter that reverses itself

This walk has an unbounded signed register `Y`, a direction bit `B` and a memory
bit `H`. All three can be chosen at input. The [earlier counter](../duplex/README.md)
held its direction fixed. Here Rule 30 computes a reversal from the parity of
the current count and the earlier memory bit, stores the decision, uses it
and repeats. A fixed word reports every visit to zero. All claims below about
arbitrary times and inputs are proved in Lean.

The controller is small enough to solve completely. Its reversals repeat
every four steps. The distinction matters for universality. The construction
uses a previous result to change an actual write, but the high digits cannot
change this controller's schedule.

## The physical operation

One step takes 64 ordinary Rule 30 ticks. Label a ray by its site at launch.
At tick `t` that ray is at physical displacement `t` to the right. At every
step boundary the four sites on rays 7, 6, 5 and 4 hold `C,H,B,D` respectively,
where `C + 2D = Y mod 4`. The 21 cells on rays 8 through 28 contain
`0x1cdd69` with the least significant bit on the left. Rays above 28
are blank. All cells below 4 are unrestricted for the following operation.

| Tick | C | H | B | D | Program |
| --- | --- | --- | --- | --- | --- |
| 0 | C | H | B | D | `0x1cdd69` |
| 50 | C | H ⊕ C | B | D ⊕ ¬C | `0x1e6207` |
| 64 | ¬C | H ⊕ C | B ⊕ (H ⊕ C) | D ⊕ [B = C] | `0x1cdd69` |

These equations hold for all 16 raw assignments. In particular the last
14 ticks read the new `H` at a time when the old `B` is still present.
The old direction determines this step's arithmetic. The new direction
determines the next step's arithmetic.

```text
H' = H XOR (Y mod 2)
B' = B XOR H'
Y' = Y + (if B then 1 else −1)
```

There are two separate single-cell diagnostics. Toggling only `C` at launch
changes `H` at tick 50 and `B` at tick 64. Toggling only `H` at tick 50
changes `B` at tick 64 and leaves the current count's two low digits alone.
At tick 128 the second digit `D` differs. These comparisons isolate the data
path. The actual simulation has no interventions.

## Two walks and a zero signal

Define the conserved orientation `u = B XOR (H AND NOT C)`.
Let `v = Y` for `u = 1` and `v = −Y` for `u = 0`. The integer

```text
z = 2v + (if H then 3C else 2 − C)
```

increases by exactly one per step. For fixed `u`, the pair of control bits
and the counter are determined by `z`. The inverse uses Euclidean remainders
even for negative integers. Put `p = z mod 4`.

```text
H = [p < 2]                    B = u XOR [p = 0]
v = 2 floor(z/4) + (if H then −(z mod 2) else z mod 2)
```

Every four steps include two reversals and change the count by +2 or −2
according to `u`. The two initial rows at `z = 0` differ at exactly site 5,
where the physical direction is stored. Thus both long-term trends are
selectable by one cell. Within each trend the signed inputs lie on one
orbit, with different starting points.

Zero occurs exactly at `z = 0` and `z = 2`. In the world coordinates of the
encoding the launch origin is `64z`. On every tick `t ≥ 0` the literal
word `011100001101010101` occupies sites −17 through 0 exactly when
`64z + t` is 0 or 128. This includes tick zero, negative initial ranks,
all intermediate ticks and all time after the last report. The walk keeps
executing after a report.

For example `H = 1, B = 0, Y = −2` begins at rank −4.

| Tick | H | B | Y | Zero word |
| ---: | ---: | ---: | ---: | --- |
| 0 | 1 | 0 | −2 | |
| 64 | 1 | 1 | −3 | |
| 128 | 0 | 1 | −2 | |
| 192 | 0 | 1 | −1 | |
| 256 | 1 | 0 | 0 | Yes |
| 320 | 1 | 1 | −1 | |
| 384 | 0 | 1 | 0 | Yes |
| 448 | 0 | 1 | 1 | |
| 512 | 1 | 0 | 2 | |

The zero word is generated from the initial alignment with a stationary
clock. It gives a local observation of the simulated count. The gate
that computes the direction receives no input from this clock.

## Initial patch and proof

The input is `H`, `B`, the sign of `Y` and its binary magnitude in
increasing significance order. The backgrounds are fixed for all inputs,
period 155 on the left and blank on the right.

At rank zero the seed has zeros on sites 1 through 4, the chosen direction
on 5, a one on 6, a zero on 7 and the program from 8 through 28. To its
left a stationary clock has gaps 10, 8, twelve copies of 10, then 8,
followed by 10 forever. Rewinding the first 146 ticks from the stationary
ten-tick processor gives the initial left rail. The bit at site 0 is low
at the end of each gap and site 1 is then zero. Left permutivity converts
equality of 18 successive clock bits into equality of the 18-cell left
prefix. Only the two designated visits have low bits at offsets 9 and 17.

For positive `z`, advance the seed by `64z` ordinary ticks. For negative
`z`, invert a finite window against its blank right side and place it at
offset `64z`. This inverse is used only to compile the input. The finite
patch runs from `cut + 64z + 1` through `28 + 64z`, where

```text
cut = −2263 − 157z       for z ≥ 0
cut = −2263 − 928|z|     for z < 0
```

The whole row after each step equals the encoding of the new state.
A bounded inverse check excludes earlier copies of the marker close to
rank zero. Farther back the blank right exterior excludes a required one.
Consequently a report is eventually seen exactly for initial `z ≤ 2`.

## Recovering the high digits

After `2^i` steps from the seed, look for the rightmost ray that differs
from the seed. It is at `7 − index(i)`, where the search need go no farther
than `2277 + 157·2^i` cells. The left rail shifts by 157 sites per step
in the moving frame. Its reference prefix of length eight distinguishes
all nonzero displacements modulo 155. Since `157·2^i` never vanishes
modulo 155, a differing cell always exists.

The same ray is the rightmost difference between any signed ranks
`z` and `z + 2^i` in that orientation. The indices strictly increase.
A ray's bit at any fixed delay therefore complements when adding `2^i`
and repeats when adding `2^(i+1)`. Compare the measured bit with the
calibration for the already recovered low `i` digits of the rank. A
difference means that digit `i` is one. Each calibration uses only
forward runs from the appropriate seed.

Read the four-cell port and the first `w + 1` such bits to recover
`Y mod 2^w`. Subtract the phase correction determined by `H,C`, divide by
two and apply the orientation from `B,H,C`. The ray bits can be read
simultaneously or from one physical column, the launch site of `C`, at
delays `index(i)`. This decoding is an external observation of ordinary
evolution. It does not yet feed back high digits into the program.

## Verification

Import [CompassSwitchFeedback](../../../Rule30/CompassSwitchFeedback.lean).
The namespace is `Rule30.Rotor.Front.Pair.Compass.Switch`.

| Property | Lean theorems |
| --- | --- |
| Full physical gate and restoration | `decision`, `command`, `pass`, `feedback` |
| Diagnostics and selectable drift | `select`, `use`, `opposite` |
| Rank, drift and physical reversals | `trajectory`, `drift`, `operation`, `reverses` |
| Finite input and whole-row simulation | `prepare`, `forever`, `simulates` |
| Every-tick marker and exact halting | `signal`, `zero`, `outcome`, `halts` |
| Unbounded addresses and recovery | `bound`, `jump`, `grows`, `bit.forward`, `capture.read` |

The replay checks a finite sample of the infinite theorem against the
native runner. The tests include all 16 raw assignments and diagnostics,
both trends, negative and positive patches, all intermediate marker checks
and direct and serial readings.

```bash
python3 -m research compass_switch -2 --rounds 12 --width 8
python3 -m unittest discover -s tests -p test_compass_switch.py
```
