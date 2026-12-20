# Detecting the end of a pulse train at a fixed site

Two independent bits can start a countdown or leave a clock running
forever. Rule 30 computes the choice on tick 6. One stationary site
can tell which branch occurred, without knowing the pulse count, the
starting phase or when the countdown should end.

The common receiver accepts **any** finite number `B` of pulses Q
followed by the 26-trit terminator F. On infinite Q it stays quiet
for all time. Each Q takes 12 ticks at the incoming port. Q and F
are successive pairs of ordinary Rule 30 cells encoded as trits by
the [Echo construction](../grid_revisit/VISIT_QUAD_MEET_ECHO.md).
The western stock repeats every 632 cells. The examples below use a
common 20-cell eastern background.

## Two equivalent ways to report an arrival

* **One row.** Inspect 26 cells starting at `j`. Pack them with the
  westernmost bit low. Starting at this word, repeat
  `x ^= (x >> 1) | (x >> 2)` twelve times. Report if the low pair
  differs from the original low pair. This is a fixed Boolean
  function of the snapshot. Equivalently, compare the original
  sites `j,j+1` to sites `j+12,j+13` twelve ticks later. Every
  finite input gives arbitrarily late reports.
* **One column.** Watch `j−1136`. Compare each sample from tick
  1,896 onward to the same site 1,896 ticks earlier. A disagreement
  reports arrival. Every finite input causes at least one disagreement.
  The two tests can report at different times.

There is no count-dependent sampling schedule. The first test needs
only one row. The second uses just two bits of a fixed time window.
For the direct loader, `j = −795`. For the generated fork, `j = 0`.

## Why every residue works

When Q keeps arriving, the western region translated by 12 sites
after 12 ticks agrees with its prior state. On one physical column
the translation meets the same 632-cell stock after
`lcm(12,632) = 1896` ticks.

After the terminator, an existing Echo transfer repeats every 408
ticks and moves 632 rays west. In ordinary coordinates it moves
224 cells west. For each nonnegative integer `k` the translated
12-tick comparison must fail at

```
tick  12 B + 1440 + 408 k
site  j + 12 B − 224 k
```

Choose a failure west of the detector. If the two comparison bits
at the detector stayed equal for long enough, the left-permutivity
of Rule 30 would imply equality a site farther west for one fewer
tick. Repeating that argument contradicts the known failure.
Choosing larger `k` gives later reports. No divisibility condition
on `B` remains.

The single-column proof works by locality. The detector begins with
at least 1,896 samples matching the live clock. If it never broke
period, everything to its west would have to match the clock by
induction on time. The first test forces a failure entirely within
that region, contradicting continued agreement.

For verification, write `S = 1896 floor(B/56) + 12 (B mod 56)`.
There are no snapshot reports before `S`, and at least one in the
closed interval from `S+1440` through `S+2887`. A column
disagreement is observed by `S+5335`. The formulas bound witnesses
in the proofs. Neither detector evaluates them.

## Replay

Build `orbit_fast` for automatic SIMD selection, then run

```sh
python -m research.general.lamp_stop.echo_stop 57 --gate
python -m unittest tests.python.general.test_lamp_stop_echo_stop
```

The 57-pulse example first reports on the snapshot at tick 3,273
and on the column at tick 5,369. The idle comparison stays silent.
The additional four runs start from the
[two-input fork](../grid_revisit/VISIT_QUAD_MEET_ECHO_FORK.md).
For the shortest program the generated gate is `u OR NOT v`.
Three inputs report at ticks 5,481 and 7,595 respectively. The
input `(0,1)` never reports. An optional single-bit intervention on
the low gate at tick 6 produces a report in simulation. This is a
separate diagnostic run.

The direct loader supplies the finite length or the infinite train.
The fork computes the choice internally, with the finite branch
length set by the program. The receiver would also work on an
unknown-length computation producing this interface. Constructing an
unbounded universal program that delivers such a termination signal
remains open.

## Lean

* [Snapshot predicate and propagation](../../../Rule30/LampStopEchoBreak.lean)
* [Idle and finite trains](../../../Rule30/LampStopEchoTrain.lean)
* [Repeated breaks](../../../Rule30/LampStopEchoSlide.lean)
* [All residues and witness bounds](../../../Rule30/LampStopEchoRepeat.lean)
* [Common exteriors](../../../Rule30/LampStopEchoInstall.lean)
* [Column locality](../../../Rule30/LampStopEchoColumn.lean)
* [Single-site theorem](../../../Rule30/LampStopEchoVertical.lean)
* [Generated choice and column bound](../../../Rule30/LampStopEchoFork.lean)
