# An eight-cell sequencer

The same eight cells can repeat one instruction or run a four-step
sequence. Read the physical word at sites t through t + 7 every two
ticks. Its layout is `D C 1 B A 0 0 K`. Everything farther right is zero.
Every site on the left is free.

[Run the sequencer](https://rule30.computer/#circuits?demo=storage&mode=sequence&word=1&state=0&t=4)

The four writable sites follow these equations simultaneously.

```text
A' = A XOR K
B' = B XOR (K AND NOT A)
C' = C XOR (A AND B)
D' = D XOR (C AND (A OR B))
```

With K low, A and B stay fixed. With K high, AB runs through
00 → 11 → 01 → 10 → 00. Starting at 00, a complete sweep increments
C + 2D modulo four. Every starting assignment goes through all 16
assignments of ABCD and returns after 32 ticks.

| Tick | A B | C D | Action on the next step |
| ---: | :---: | :---: | --- |
| 0 | 00 | 00 | Hold the data |
| 2 | 11 | 00 | Invert C and XOR its old value into D |
| 4 | 01 | 10 | XOR C into D |
| 6 | 10 | 11 | XOR C into D |
| 8 | 00 | 10 | Hold the data |

Call the adjacent site to the left E. It toggles at each step exactly
when C and D agree. Undoing the C write at tick four changes both D and
E at tick six. The experiment works for any starting C, D and E, after
any number of complete 32-tick periods.

[Sequencer.lean](../../../Rule30/Sequencer.lean) verifies the return of the full
interface, exact cycle length, coverage, increment and readback. The
eight-cell core has finite state. Its outputs can affect cells farther
left. The cells farther left cannot change K.

```sh
make orbit_fast
python3 -m research sequencer 0000 --compare
python3 -m research sequencer 0110 --hold
```
