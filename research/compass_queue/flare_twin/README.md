# A physical half adder on two independent Queue taps

Take the [three-state switch](../../forward_loom/switch/README.md) and any list
of at least one transformation. Let a be the register's entry site.
Replace its input by a 20-tick preparation on the same period-143
background. At a+8 write the 22-bit word

    0x3eb91e + 64 b + c

in increasing site order, with zeros above it. The inputs b and c
are binary. All other cells of the **entire initial row** stay fixed
when either input changes. The first bit sits at a+14, the second at
a+8. These are exactly taps one and four of a moving raw-table Queue
with period 32 for the program (101010,0100,ε,ε). The four possible
upper words arise from the single origin 0x3eb886 at the launch ages
of the corresponding two-bit prefixes, with any suffix.

At tick 20 site a+4 holds **b AND c** and a+2 holds **b XOR c**.
The three possible outputs give the three switch states.

| Input | Register | a+4 | a+2 |
| --- | --- | --- | --- |
| 00 | second | 0 | 0 |
| 01 or 10 | third | 0 | 1 |
| 11 | first | 1 | 0 |

Every subsequent transformation uses that computed state.
`Twin.observe` gives both cells after every prefix. With h
transformations the final state first produces a literal 0011 at
sites −2 through 1 at tick 21736h+36. The other states remain
silent forever. For an identity transformation the circuit reports
AND. Run `python -m research compass_queue_flare_twin` to replay all four
ordinary light cones. Only input 11 rings, at 21772.

## The growing program

`Growth.Twin.code` receives an initial word b c u. The controller
takes only u. It requests a nonzero sum if the total length is 3
modulo four and a sum of two otherwise. It then applies the commands
for 00u from the [language test](../flare_growth_switch/README.md).
This gives an exact every-tick detector on the following input classes.

* All tapes of length 3 modulo four.
* All tapes of length 0 modulo four for which the remaining suffix
  has phase-0 and phase-1 ones either both present or both absent.

The detector has no false positives on any tape, including the empty
one. Outside the stated classes it can miss marks. It samples the
initial pair. Later Queue commands are independent of the register
after the two input cells feed it.

The generic Lean files are `CompassQueueFlareTwin`, `TwinResult`,
`TwinClock` and `TwinCode` with the common prefix. The case study
is `CompassQueueFlareGrowthTwin`. `CompassQueueFlareFollow` and
`CompassQueueFlareGrowthTerminalRun` also give the positive-duration
simulation for the earlier [one-cell probe](../flare_probe/README.md),
with each launch at its actual Queue time.
