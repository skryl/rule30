# Fourteen generated instructions per transit

The [ten linked operations](../seven_loop/README.md) and their
four auxiliary operands occur as **fourteen strictly ordered active
binary instructions** in the fixed 3384-phase cyclic tag program.
There is one such group per transit. With N transits, all 14N launches
lie after the original tape has been consumed and before any marked
instruction. A launch means the head bit is one and the table phase
selects the appendant for the indicated data token.

For transit n, put T = 726+70n and c = 15(N−1−n). Use u for the
equality of a and b. The two phase columns below give the actual
program phase when the value in the third column is zero or one.
All indices start at zero.

| Physical tick | Site | Operand | Phase on 0 | Phase on 1 |
|---|---|---|---|---|
| T | c+30 | u | 317 | 332 |
| T+1 | c+29 | u | 375 | 390 |
| T+11 | c+24 | a AND NOT b | 143 | 158 |
| T+37 | c+19 | a OR NOT b | 27 | 42 |
| T+48 | c+15 | u | 259 | 274 |
| T+48 | c+17 | NOT b | 259 | 274 |
| T+48 | c+18 | a AND NOT b | 259 | 274 |
| T+49 | c+16 | a | 317 | 332 |
| T+49 | c+17 | NOT b | 317 | 332 |
| T+50 | c+17 | u | 375 | 390 |
| T+54 | c+16 | NOT a OR b | 201 | 216 |
| T+60 | c+16 | NOT a | 143 | 158 |
| T+60 | c+18 | u | 143 | 158 |
| T+61 | c+17 | b | 201 | 216 |

The two uses of NOT b occur at different launches in consecutive
physical frames. In the source, other steps occur between all these
instructions. The source creates each data token by advancing its
own clock and data sweeps. The local XORs and veto are physical
effects in Rule 30. The corresponding active instructions here
begin the source data scan.

## Order and freshness

For a physical frame at tick d and site j, put
k = bit_length(150+15N) + d. The binary source step relative to
the frame start is exactly

```
8460 × 2^k + 3384 × (d+j) + selected_phase
```

Each clock pair occupies 8460 bits. The separator and preceding
data tokens occupy 3384 bits each. This gives the exact phase and
orders the occupied data slots within each frame.

For clock length L = 2 × 2^k, the proof also counts at least
L(L−2) binary steps between consecutive frame starts. From d = 16
on this interval contains the whole starting frame scan. By then
the clock prefix alone is at least as long as the original binary
input. A cyclic tag step consumes one bit from the head and appends
only at the end. All the displayed head ones therefore came from
earlier source instructions.

This result uses the unprepared period-15 orbit. It has the same
two literal inputs and fixed data pattern in every transit. The
source marks eventually for all four input choices. The separate
programmable selector uses a prepared left side.

## Verification

Import `Rule30.CompassBellApertureSevenCircuitPhases`. The principal
statement is `Rule30.Watched.Control.Seven.Edge.Duet.Loop.generatedCommands`.
Within this namespace, `atPort`, `instruction` and `sequence` give
the physical cell, the active source instruction and strict ordering.
Under `Edge.ScanHead`, `activeAt`, `roundCost`, `fitsInside` and
`schedule` supply the exact index and one joint timeline.

```sh
python3 -m research compass_bell_aperture_seven_order 47
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_order.py'
```

The script samples all physical operands, computes the exact offsets
and checks the corresponding binary tokens and appendants. A separate
test checks the offset formula on a directly materialized small frame.
The full source scans grow exponentially. The all-distance assertion
and actual order on the binary source orbit come from Lean.

The explicit phase formula at physical tick d is 27 + 58(d mod 7) +
15 times the bit value. Theorem `phaseOfHead` verifies this formula
on the same ordered launches. Theorem `afterTape` gives the bound
that for N positive every marked step has source index at least
the initial binary tape length plus 14N.
