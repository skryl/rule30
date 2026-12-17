# Two geometric counters and a live transfer

A single ordinary Rule 30 trajectory realizes
`(A,N) ↦ (A+1,N−1)` at every positive opening for independent
natural A and N. It reaches `(A+N,0)`. All three early tap
writes hold at the final zero. The terminal claim stops there.

## Read the actual distances

Use the moving frame, in which ray j at tick t is physical site
j+t. One transfer takes **3,102,720 ticks**. At an opening, with
a fixed reserve B ≥ 0, read the following.

* The westernmost one is at `−904966 − B − 6205440 A`.
* Starting at ray 11, the first difference from the shifted
  period-101 stock is at `14 + 2792448 N`.
* Rays −12, −16 and −17 hold `0, A mod 2, floor(A/2) mod 2`.

The distance units are different. Each changes by one unit in
its own direction over exactly the same interval. In particular,
the westernmost one moves west by one site per ordinary tick
in laboratory coordinates.

The [growing clock](../probe_counter/README.md) at age
`7+48A` with eastern distance `48N` gives the canonical row
`startPair A N` with B = 0. The less restrictive `Distances`
invariant also permits **arbitrary initial material** strictly
between the westernmost one and ray −17. Only the western edge,
15-cell register interface, emitter and eastern marker are
required. A finite program in this gap cannot change either
distance or the repeated arithmetic.

## A real decision before the long return

Put `K=x[−16]`, `L=x[−17]` and `P=[N>0]`. The physical
readings from every opening, including zero, are

| Tick | Ray | Reading |
| ---: | ---: | --- |
| 11 | 0 | `[N=0]` |
| 20 | −12 and −13 | `P` |
| 21 | −17 | `H = L XOR (NOT K AND P)` |
| 22 | −16 | `D = K XOR P` |

Flipping just the actual signal at tick 11 on a positive opening
forces all three early writes to their terminal values. This
intervention makes no promise about the rest of the trajectory.

With a positive distance, the uninterrupted orbit contains two
successive three-tap operations, each lasting 1,551,360 ticks.
The first copies all three short writes, including H and D,
back to their original rays. The second starts on that same row
and copies its own physical writes again. At the full return,
the bits are `0, D, NOT H`, so the two arithmetic bits now hold
`NOT K, L XOR K`. The full western distance has increased by one.
At zero, P is false, so the three short writes are `0,K,L`.

## A stationary observation

Choose a visit i before choosing N ≥ i. One common western program
for the chosen initial A listens to H at tick `3102720·i+21`.
It retains both arithmetic bits through every later transfer.
The actual written H determines a detector on stationary sites
−64 through 72. Its full truth table follows.

| (A+i) mod 4 | Condition for an alarm |
| ---: | --- |
| 0 | N > i |
| 1 | Never |
| 2 | N = i |
| 3 | Always |

The periodic receiver gives an all-time exclusion proof. To
keep an actual finite western edge too, choose any horizon U
and clip the lower program outside the corresponding light cone.
`Observe.station.ready` gives both distances on the same row and
exactly the same alarm test through U. The reserve depends on
the horizon and the receiver translation. Choose U at least
the alarm date to include the decision. There is no exclusion
claim after U for this clipped version.

One initial cell at the position of the earlier marker suffices
to change N from i+1 to i without altering the preceding lower
history. On the canonical row `Twin.samePast` proves equality
on all rays below 11 through the selected opening. On the
clipped receiver `Observe.station.single` gives the exact
physical edit site.

## Reproduction

```sh
lake build Rule30.DoubleTapeProbeTwinLimits
make orbit_fast
python3 -B -m unittest discover -s tests -p test_double_tape_probe_twin.py
python3 -B -m research double_tape_probe_twin 2 1 --station
python3 -B -m research double_tape_probe_twin 0 1 --full
```

The first replay uses the shorter verified-overlap Five guard.
For A = 2, N = 1 and visit 0 the optional marker is physical site
1557. With no edit the early writes are `1,1,0`, the packet path
is `0,2` and the alarm is absent. Clearing only that marker
gives `0,0,1`, packet path `4,0` and the detector word at 3371.
The Lean construction uses the uniform guard. Its dates and
translation differ. The full replay checks all three openings
including the intermediate half, on one unedited cone through
tick 3,102,742. The large full replay is separate from unit tests.

The Lean namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter`.
See `Seven.Ready.signal`, `.forceZero` and `.copy` for the
short writes, `Twin.transfer` and `.endAt` for the canonical
orbit, `gap.free` and `Distances.transfer` for independent
commands, and `Observe.Loaded.shared` and `Observe.station.event`
for the stationary versions.

## Two structural limits

The western edge is already traveling west at light speed.
`Distances.monotone` proves that no causal change of origin
can turn this specific edge encoding into a decrement.

For the canonical age encoding, every fixed finite observation
on input A recurs on arbitrarily large western inputs with the
same N. Dyadic returns restore every ray above a chosen cutoff.
`startPair.noZero` therefore rules out an eventual fixed-window
hit recognizing precisely A = 0 on that family. This argument
does not cover arbitrary separately prepared western programs.

The transfer and the eastern zero branch are unbounded across
the family. Reversing the transfer or implementing a general
two-counter instruction set still requires new machinery.
