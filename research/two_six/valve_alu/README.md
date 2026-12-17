# Physical arithmetic on the two-counter header

The same 17 cells used for the [zero test](../valve/README.md) supply
all three bits of every new base-six digit. `Valve.ALU.stream` and
`Valve.ALU.trace` cover every instruction of every stored program,
including arbitrarily many repetitions of the same loop. The physical
samples feed the writer directly. The new sweep reaches exactly the
same rows at exactly the same times as the previous arithmetic sweep.

The clock remains external. It reads the instruction and source bits,
chooses literal packet phases and arranges the writes. It can now
omit all digit arithmetic and divisibility tests. Automatic physical
scheduling, faithful feedback after interventions and a fixed-size
halt detector remain open.

## Three samples per digit

Let a,b,c be the preceding, current and following source digits,
with zero at either end. Define S(d,e) by wiring bit 0 of d and
bits 1 and 2 of e. For a pair (d,k), find the first occurrence of
the literal packet `Valve.code d false` and read moving site −2
exactly k ticks later. All three searches begin on the same row
and all three measurements lie on the same unmodified orbit.

| Mode | Bit 0 | Bit 1 | Bit 2 | Verified digit |
|---|---|---|---|---|
| Stay | (b,316) | (b,52) | (b,9) | b |
| Twice | (a,314) | (b,24) | (b,20) | 2·(b mod 3) + ⌊a/3⌋ |
| Triple | (S(b,a),105) | (S(b,a),24) | (S(b,a),65) | 3·(b mod 2) + ⌊a/2⌋ |
| Half | (S(c,b),105) | (S(c,b),24) | (S(c,b),65) | ⌊b/2⌋ + 3·(c mod 2) |
| Third | (b,314) | (c,24) | (c,20) | ⌊b/3⌋ + 2·(c mod 3) |

`ALU.measured` connects each timed physical sample to its packet.
`ALU.computed` proves the table. `ALU.timing` shows bit 0 always
arrives last, between ticks 77 and 571 inclusive. The delays 314
and 316 include one extra header cycle to give that ordering.

The controller retains the two earlier samples, destination address
and elapsed time. At the final sample it hands a fresh row to
`Latch.push`, which reads that cell for the low bit and continues the
ordinary orbit. Any digit 0 through 5 differs from sentinel 7, so
the earliest aligned write waits at least 2^i ticks where i≥10 is
the current address. All three samples fit inside that interval.
`ALU.put_eq` proves the new write agrees exactly with the original
one. `ALU.flow_eq` applies this reasoning to each digit, including
the last extra digit.

## Causal test

`ALU.fork` changes exactly the last sampled cell. Both the original
and the edited physical rows resume with identical retained context.
At the same logical address they emit d and d XOR 1, respectively,
followed by sentinel 7. Each is a legal base-six digit. Their times
and physical tap positions can differ. The edit may disturb the old
log. The unedited trajectory is the one covered by `ALU.equivalent`.

For a stored one-label INC-X loop with both counters initially zero,
the first instruction reaches the following events.

| Address | Final sample tick | Digit | Write tick | Edited digit | Edited write tick |
|---|---:|---:|---:|---:|---:|
| 13 | 35,772 | 2 | 289,161 | 3 | 240,009 |
| 16 | 289,500 | 0 | 3,631,497 | 1 | 485,769 |

These two rows are separate interventions on the unedited trajectory.
The tests replay the physical futures and check both the digit and
sentinel after each write. They also exercise all 1,080 combinations
of arithmetic mode and input triple.

```sh
lake build Rule30.TwoSixValveALURun
python -m unittest discover -s tests -p 'test_two_six_valve*.py'
python -m research two_six_valve_alu
python -m research two_six_valve_alu --operation incY
```
