# Five physical transfers give NOR

The [archive](../valve_archive/README.md) copies a bit by waiting for two
simultaneous Rule 30 samples to agree on a positive carry. A fixed sequence
of five such copies implements NOR. Neither the truth values nor the
resulting delays are parameters of the sequence.

## Why a third ray changes

Write `i ← j` for a copy from earlier tap `j` to later tap `i`. Put
`P = 2^i`. At each positive carry of the preceding tap, every raw bit
below index `i` has returned and bit `i` has flipped relative to the last
carry. Take the first such carry where the two bits agree. The elapsed
time is `P` if initially unequal and `2P` if initially equal.

Let `r,x,y < i`. Use relative values, taking `r` as logical zero. Execute
the following five copies, even when a destination already agrees.

```
i   ← r
i+1 ← r
i   ← x
i   ← y
i   ← r
```

The first two copies put both fresh bits at zero. The last three visit
the closed sequence of raw values `r,x,y,r` on tap `i`. The sequence
has zero changes if both logical inputs are zero, and two changes
otherwise. This gives the complete timing table.

| Inputs | Duration of last three copies | Logical output on tap i+1 |
|---|---|---|
| 00 | 6P | 1 |
| 01, 10, 11 | 4P | 0 |

Tap `i+1` has antiperiod `2P`. During those last three copies the
sequencer does not read it. Its physical value toggles on the first row
of the table and returns on the second. Thus the gate preserves all older
raw bits, cleans tap `i`, and writes NOR on tap `i+1`. It consumes
between `7P` and `12P` ticks after the addresses are ready. With a
previously initialized tap `i` and a dirty target `i+1`, the last three
copies alone implement a conditional XOR.

## A uniform two-counter observer

[TwoSixValveNorResult.lean](../../../Rule30/TwoSixValveNorResult.lean) proves
`Nor.Register.correct p c n` for every finite instruction table, every
initial configuration and every instruction count, including zero.
`equivalent` gives the corresponding halting equivalence. The seed has
blank tails and a finite patch of length `17 + total m d`, where
`m + 1` is the number of labels and `d = X + Y + 1`.

* Site −3 emits the two unary lengths followed by the raw program,
  pointer, blank alarm bit and little-endian base-six digits of
  `2^X 3^Y`. The leading zero is the reference. Startup copies this
  stream onto discovered taps.
* A NOR formula computes the initial alarm from the table and pointer.
  Every subsequent layer computes the entire new logical record,
  adding one digit. Each output depends only on the control fields,
  the low digit and three neighboring digits. Zero extension uses the
  reference tap.
* The schedule is shared by every program and input with the same two
  lengths. Every branch of the formula compiler executes. The observer
  never selects an instruction, tests a counter, or computes a register
  digit. At each checkpoint the decision is one raw Rule 30 cell on an
  already discovered moving ray. `At.unique` proves the lengths and
  checkpoint time are unambiguous.

The scanner, occurrence dividers, comparisons, startup and fixed-order
sequencer are external. They do real work in choosing the observation
times. There are no writes to the orbit after initialization. The result
does not give a stationary finite detector. Fresh taps accumulate and
the time per gate grows exponentially with its tap index. The current
truth-table synthesis is exponential in the number of its local inputs.

## Verification

```
lake build Rule30.TwoSixValveNorResult
python -m unittest discover -s tests -p test_two_six_valve_nor.py
python -m research two_six_valve_nor --phase 3
```

The executable checks all 32 input and scratch phases of a physical
gate. It also runs a five-gate XOR on a single-marker orbit, including
online address discovery, alignment and the actual first-equality waits.
Starting at tick 3, this circuit completes at tick 55,475. Tests check
the stationary input and the machine schema separately. Full physical
truth-table execution is covered by the Lean theorem and is too large
for these replays.
