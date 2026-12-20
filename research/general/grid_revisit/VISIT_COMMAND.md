# A 16-instruction gate on two unbounded counts

Choose an eastern count i, a western count a and a four-bit instruction.
All three fields are independent. One Rule 30 run computes their
arithmetic sum s = i + a, then returns a single bit

    output = bit₂(s) XOR instruction[s mod 4]

Here bit zero is least significant. The instruction is a truth table
on the low two bits. Bit zero of the instruction applies to 00, bit
one to 01, bit two to 10 and bit three to 11. Each instruction toggles
the third bit exactly when the corresponding function is true.

| Hex | Function on x = bit₁, y = bit₀ | Hex | Function |
|---|---|---|---|
| 0 | never | 8 | x AND y |
| 1 | NOR | 9 | equality |
| 2 | (NOT x) AND y | A | y |
| 3 | NOT x | B | x implies y |
| 4 | x AND (NOT y) | C | x |
| 5 | NOT y | D | y implies x |
| 6 | XOR | E | OR |
| 7 | NAND | F | always |

## Find the answer on the orbit

Watch site x = t from tick t = 0. On the first **000** across three
consecutive observations, wait 32 more ticks. At that time read site
x = t − 6. The observer does not need the counts, the instruction or
a clock phase. This is a moving completion signal. Every instruction
finishes. It is distinct from a stationary signal for halting a
general program.

```sh
python3 -m research.general.grid_revisit.grid_revisit_visit_command 2 3 6
# avx512 first 000 ends at 189 answer 0 tick 221 site 215
python3 -m research.general.grid_revisit.grid_revisit_visit_command 2 3 8
# avx512 first 000 ends at 189 answer 1 tick 221 site 215
```

In both runs the sum is 5, or 101 in binary. XOR on 01 is high,
so it flips the leading one to zero. AND on 01 is low and leaves it
alone. The [native replay](grid_revisit_visit_command.py) varies only
the cells in the 252-site instruction from sites 0 through 251.

## Why the inputs are independent

The [two-count register](VISIT.md) stores the western input at sites
below zero. It is initialized with two extra periods. The eastern
count is i identical 20-cell records beyond the opcode, followed
by a common 16-cell head. Both exteriors are blank. The lengths of
the fields can grow without any change to the instruction.

[Sixteen fixed paths](../../../Rule30/GridRevisitVisitCommandPaths.lean)
produce the same 13 full 12-tick periods and a high register.
That register acts as one more period on the western field.
The two input counts and the 16-period offset are therefore
[combined before the last 29 ticks](../../../Rule30/GridRevisitVisitCommandRun.lean).
The offset is zero modulo eight. The remaining 29-tick sequence
implements the selected truth table. The full value s + 16 can
still be reconstructed to any requested precision with the external
decoder. The output itself is a raw cell.

[Lean checks the layout and answer](../../../Rule30/GridRevisitVisitCommandBoard.lean)
for every i, a and every opcode. It also proves [the first 000](../../../Rule30/GridRevisitVisitCommandSignal.lean)
ends at tick 165 + 12i and excludes earlier reports. The replay
uses a finite simulation budget. Its listener examines every tick.

[A second construction](../../../Rule30/GridRevisitVisitLogicPhysical.lean)
separates the zero event and the stored latch. At the final visit
one pin goes high at age six, a stored bit changes at age twelve and
the third-digit output follows at age fourteen. Changing either
generated control cell on its own reverses the output. This causal
test uses a different 292-cell field and its own timing.

[Writing a bit and restoring its address](VISIT_WRITE.md) gives a
428-site version with an independently settable target.
