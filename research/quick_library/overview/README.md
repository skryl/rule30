# Two stored inputs drive the stationary mixer

A pair of bits can wait in a stationary [two-bank register](../../watch/banks/README.md)
for any programmed number of eight-tick cycles. A 103-tick instruction
then applies any of the 16 binary truth tables and places the answer in
both physical input cells of the [mixer](../../quick/mixer/README.md). The same Rule 30
row can keep sampling its evolving right side indefinitely.

For example, choose XOR, put ones at both inputs and wait three cycles.
At ticks 41, 49, 57 and 65 the register holds both bits. At tick 168
the answer is zero at sites 7 and 9. A single `emit` makes the five-cell
word **00001** appear at sites 1 through 5 at tick 185, exactly once.
With just the second input changed to zero, that detector is silent
forever.

## Physical layout

Bit zero of the following integer is at site 1. Sites 21 and 23 hold
the independent input bits a and b. The suffix begins at site 69.

```
0x1060932 | (a << 20) | (b << 22) | (suffix << 68)
```

Compiled suffixes are finite bit lists in increasing site order,
followed by a one and then zeros. Changing the inputs or suffix never
changes the initial cells at or left of site 0. Truth table f uses
bit **2a + b**. For instance, 6 is XOR, 8 is AND and 7 is NAND.

| Tick | Physical reading |
| --- | --- |
| 0 | Sites 21 and 23 hold a and b. |
| 41 + 8k for 0 ≤ k ≤ n | Site 14 holds NOT a. Site 10 if a is one, or site 17 if a is zero, holds b. |
| T = 144 + 8n | Sites 7 and 9 both hold f(a,b). The mixer starts immediately. |
| T + 54j | Sites 7 and 9 hold the register v for instruction j. |
| T + 54j + 19 | Site 10 supplies the physical operand u of a sample instruction. |

The storage invariant includes every higher bit. Four ticks toggle the
stored value while preserving the selected bank. Four more ticks recover
the original value. The gate combines one of ten verified transitions
with holds, padding and inversions so every table takes the same time.

## An exact output on the same orbit

An instruction maps v to NOR(v,u) on `sample`, NOT v on `emit`, and zero
on `clear`. For a finite list, **00001** occurs exactly at
T + 54j + 17 for the `emit` instructions whose incoming register is zero.
This includes silence before the handoff and silence at every tick after
the list. Every finite list, wait and gate uses the same 2145-cell period
to the left of the finite patch and the same zero period on the right.

The finite encoder takes one bit string. First come n ones and a zero,
then the four truth table bits in order from index 0 through index 3.
The mixer uses pairs 00 for sample, 01 for emit, 10 for clear and 11
for the end. The two operands and any saved suffix come last. The
encoder computes the initial cells from this description. Execution
then uses Rule 30 alone.

For a periodic program the left period may depend on the program, gate
and wait. No input-dependent time limit is needed. In the alternating
program `sample, emit`, set U(i) to site 10 at T + 19 + 108i. A report
occurs at T + 71 + 108k exactly when f(a,b) is true or at least one of
U(0) through U(k) is true. There are no reports at any other ticks.

The initial delay is part of the program. The later samples are actual
cells of the evolving configuration. This construction leaves open how
to restore the pair from two independently computed results, access
a growing supply of logical operands and recognize halting of a
universal source machine.

## Verification

Import [Rule30.QuickLibraryCode](../../../Rule30/QuickLibraryCode.lean).
The names below use the namespace `Rule30.Quick.Seven.Library`.

* `advance` and `verify` check a variable-width list of allowed low
  prefixes at each tick. Both choices for the next unknown high bit
  are checked. `Wire.thenDo` composes the prescribed left columns.
* `literal`, `loaded`, `gates`, `evaluate` and `transfer` certify input
  placement, both stored cells and the physical handoff on one orbit.
* `fixed` and `encoded` establish the common tails for finite programs.
  `Result.active`, `Result.finite` and `once` describe their execution
  and all reports. The theorem `compile` covers all well-formed bit
  strings under one encoding.
* `cyclic`, `Result.online`, `Result.alarm` and `alarm` cover every
  repetition on the periodic encoding.

```sh
python3 -m research quick_library --wait 7 --cycles 20
python3 -m unittest discover -s tests -p test_quick_library.py
```

The Python checker independently rebuilds the finite prefix transitions,
then simulates ordinary Rule 30 on the physical light cones. It checks
128 finite runs with the native runner when available. The Lean kernel
checks the transition tables independently and the proofs cover every
duration and suffix.

For a different use of the same register, see the
[repeated address selector](../study_return/README.md). It can carry a
stored result back from arbitrarily far away.
