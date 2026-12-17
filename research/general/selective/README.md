# Computed addressing in 45 cells

One physical bit S chooses which of two independent memory cells to
toggle. The program computes the next address at the same time. A later
gate reads the cell just written. Changing the other memory cell alone
does not change that read. Rule 30 performs each operation and restores
the layout for the next round.

[Step through the AND program](https://rule30.computer/#circuits?demo=storage&mode=address&word=8&state=48&t=16384)

## Follow two writes

Choose `8`, the AND truth table, and start with `A B S M0 M1 R = 1 1 0 0 0 0`.
The first write changes M0, and AND changes the address to 1. The next
write changes M1, leaving M0 alone. With either input low the same
program keeps selecting M0.

| Write tick | Cell changed | M0 M1 | Next S | Read tick | Physical R | Bit read |
| ---: | :---: | :---: | ---: | ---: | ---: | ---: |
| 8,192 | M0 | 1 0 | 1 | 13,420 | 0 | 1 |
| 16,384 | M1 | 1 1 | 0 | 21,612 | 0 | 1 |
| 24,576 | M0 | 0 1 | 1 | 29,804 | 1 | 0 |
| 32,768 | M1 | 0 0 | 0 | 37,996 | 0 | 0 |

R is a reversible output. Its old value and one program-dependent bit
set the polarity, so reading a 1 can produce either color. In the second
row, change only M1 at tick 16,384 in a separate copy. R becomes 1 at
tick 21,612. Change only M0 instead and R remains 0.

```sh
make orbit_fast address_search
python3 -m research selective 8 110000
python3 -m research selective 8 100000
python3 -m research selective --check
./address_search
```

## Physical layout

Read the following sites from left to right starting at site t on tick t.

```text
R   M0   M1   S   1   B   A   [38 program bits, low bit first]
```

Every site on the right is blank. All sites on the left are free. The
program is one of 16 constants in [Address.lean](../../../Rule30/Address.lean).
For a particular program let P be its round length, L its read delay,
and F its truth table with bit index A + 2B. In one round the new state is

```text
S'  = S XOR F(A,B)
M0' = M0 XOR NOT S
M1' = M1 XOR S
R'  = R XOR accumulator[A + 2B + 4S + 8M1 + 16M0]
```

A, B, the spacer and all 38 program bits return unchanged. The read
happens L ticks after this write, before the following write. The
physical site at the left end of the register then holds

```text
R' XOR polarity[A + 2B + 4S'] XOR M'[S]
```

Here M'[S] uses the address **before** the write. It is recovered inside
the circuit because S' XOR F(A,B) = S. Evolving the row requires no
decoding or intervention. The table and these equations describe what
is visible in it.

## How to check it

[The AVX search](../../../native/address_search.cpp) enumerates periodic program words,
uses conjugation to visit every starting phase and tests potential read
times over all inputs. [The independent replay](selective.py) checks
all 1,024 program and state pairs plus the one-bit comparisons. It uses
the same seed constants as Lean and computes ordinary Rule 30 updates.

[CheckedStrip.lean](../../../Rule30/CheckedStrip.lean) relates packed lanes to the
actual infinite row. [Address.lean](../../../Rule30/Address.lean) checks all 64
inputs in parallel for each of the 16 programs. In
[AddressRead.lean](../../../Rule30/AddressRead.lean), `compiled` implements every
two-input address function. `loaded.forever` and `handoff` verify the
update and read at every round. `redirect` changes one computed address
in a copy. `causal` and `computed` prove that the reader responds to
exactly one memory cell.

## Limit

S either stays put or alternates. A and B are constant, so the reader
cannot send an answer back to change the choice of address. All six
register bits return in at most eight rounds (`returns`). The open task
is to let a memory read drive subsequent addressing as storage grows.
