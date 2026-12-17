# Streaming acceptance for two-counter writes

`Rule30.Two.Six.Valve.Pipe` replaces the exponentially long
write timer of [Grid](../valve_grid/README.md) with a line of
one-bit equality gates. The controller advances on each Rule 30
tick. The first pulse at the end of the line recognizes the
correct physical write. No power of two or absolute date is
an input to the update.

This is an **external controller** on the moving rays. Its
storage and number of probes grow with the frontier. The
current result assumes access to the moving tap positions.
The equality gates, storage, address generation and signal
routing have no implementation as Rule 30 cells here.

## The return test

Let `xⱼ(t)` be the raw value on moving ray `j` at tick `t`.
At an accepted prefix of width `i` and logical time `a`, gate
`j < i` holds a phase bit

```
rⱼ = xⱼ(a+j)
```

The skew by `j` is essential. Gate zero gets the current result
of a six-ray equality test for the requested letter and a new
sentinel. On every tick, every gate passes its incoming bit
to the next gate exactly when its live ray agrees with its
phase. The bit injected at time `t` therefore emerges at
`t+i` precisely when the target matched at `t` and

```
xⱼ(t+j) = rⱼ    for all j < i.
```

For `t ≥ a` that second condition is equivalent to
`2^i ∣ (t−a)`. Induct on the line length. The first `j` gates
guarantee a multiple of `2^j`. The next ray flips for an odd
multiple of that period and agrees for an even multiple,
at every starting phase.

The accepted letter protects three new rays. Their phases are
due at `t+i`, `t+i+1` and `t+i+2`, beginning exactly when
acceptance is discovered. The existing phases are still right.
At `t+i+3` the new port is ready. Each gate needs one stored
phase bit and one travelling bit for this return test.

## Live operands and instructions

A separate shift register can transport any wanted observation
alongside the travelling bit. The register may start empty when
its request is issued. At the next ready port it returns the
value at the accepted tick, so no random access to past rows is
needed. This works for the following inputs.

- Two adjacent source digits feed each arithmetic round. A
  previous digit is retained by the finite arithmetic controller.
- The first active digit selects the next instruction. Its
  parity is recovered from the raw one- or two-tick measurement
  at a stationary physical site and the three neighboring cells
  used by [Echo](../valve_echo/README.md). The two upper bits are
  separate live reads.
- One channel transports the alarm bit from the auxiliary
  control record.

Arithmetic starts at the new ready port. The three samples on
the [17-cell header](../valve_alu/README.md) supply the actual
next letter. All gate packets finish within 571 ticks. Since
the grid starts at width at least ten and `i+571 ≤ 2^i`, the
gate setup always ends in time for the first possible write.
No target digit list or successful date is supplied to the
operational dispatch. The finite program, program counter,
active digit position, digit count and shift-register wiring
still belong to the controller.

## Verified interface

Build with `lake build Rule30.TwoSixValvePipeResult`. The
following names are in the `Pipe` namespace.

- `aligned`, `tick`, `travels`, `cold` and `Armed.first` specify
  the line and prove the first output pulse rule.
- `assemble`, `detected`, `stream` and `unique` prove extension
  and repeated writes. Any setup time from 0 through 571 works.
- `Move.fresh`, `parity_eq`, `stored` and `execute` supply
  the shift registers, echo and physical arithmetic.
- `startup` synchronizes on the first raw input match.
  `program` recovers the actual program table at that point.
  `step`, `deterministic` and `actual` connect the operational
  dispatch and every reachable port to the grid.
- `output` proves the alarm for every completed transition on
  the unedited orbit. `equivalent` identifies halting with the
  existence of an accepted port carrying a high alarm.

The proof uses absolute tick labels to state correctness. The
only timing test in a letter request is the first emitted
pulse. The one-bit alarm is read at accepted ports. Unqualified
readings of the raw alarm ray can still give false positives.

## Replay

```sh
python3 -m research two_six_valve_pipe --max-rays 22
python3 -m research two_six_valve_pipe --halt --max-rays 22
python3 -m research two_six_valve_pipe --finish --max-rays 28
python3 -m research two_six_valve_pipe --halt --finish --max-rays 28
python3 -m unittest tests.python.two_six.test_two_six_valve_pipe
```

The replay calibrates the finite list of taps from the seed
using column periods, which can require exponential memory.
After calibration it streams consecutive physical rows in
blocks. Each block uses parallel prefix XOR to evaluate the
same triangular Rule 30 update. The scalar `tick` tests check
the batched acceptance against the gate recurrence. The blank
interval between accepted writes is traversed, without jumping
to a calculated return time.

| Single-label program | Boot match | Control match | Full match | Full ready | Alarm |
| --- | ---: | ---: | ---: | ---: | ---: |
| Increment X and loop | 5,513 | 2,468,233 | 137,210,249 | 137,210,274 | 0 |
| HALT | 7,723 | 1,741,355 | 46,830,123 | 46,830,148 | 1 |

For both programs the frontier after one full instruction has
25 protected rays. Detection and extension account for the
25-tick gap between the full match and the next ready port.
