# A programmable halt on the original Bobbin source

Two independent X/Y registers complement themselves for any prescribed
number n of sweeps. The next sweep releases a gate that tests the **bits
then present**. Any of the sixteen Boolean functions can control actual
binary queue exhaustion. When the test is false the queue survives
forever and repeats with the same command phase.

For example, choose AND, start at 00, and release after three sweeps.

| Sweep | First command | Operand commands | Ordinary bits | Alternate bits |
|---:|---:|---:|---:|---:|
| 0 | 0 | 142, 152 | 00 | 10 |
| 1 | 320 | 422, 432 | 11 | 01 |
| 2 | 560 | 612, 622 | 00 | 10 |
| 3 | 700 | 722, 732 | 11 | 01 |

The ordinary run exhausts at command 919. The alternate run is still
live at 1,161 with queue `01000`, which repeats after ten commands
with the same phase. Both runs are unedited. A separate diagnostic
starts from the ordinary run and changes just its first X to Y at
command 560. The complete state then coincides with the alternate run.

## Encoding

Use the five appendants `10000,00100,01000,0,00110`. Encode each
residue r as a five-bit record with one high at zero-based offset r.
Thus 1 is X = `01000`, and 2 is Y = `00100`. Encode a false operand as
X and a true operand as Y, independently of the gate and deadline.

The installation consists of three residue strings, each converted to
binary with this encoding. Use [Cubic](../cubic/README.md)
for the outer timers.

1. Install `timer(n).fill(1)`.
2. Select the following nine-record program. For odd n exchange 1 and
   2 in the seven **constants** before substituting operands A and B.
3. Install `timer(n).fill(4)`.

| Gate | Program | Gate | Program |
|---:|:---|---:|:---|
| 0 | `20A0B0200` | 8 | `20A2B1000` |
| 1 | `00A2B0111` | 9 | `11A1B1000` |
| 2 | `10A1B1000` | 10 | `11A1B2011` |
| 3 | `21A1B1100` | 11 | `01A1B0110` |
| 4 | `22A2B2200` | 12 | `11A1B0001` |
| 5 | `11A1B2100` | 13 | `10A1B2100` |
| 6 | `22A2B2020` | 14 | `10A1B0101` |
| 7 | `10A2B1111` | 15 | `10A2B1011` |

Bit `2*A+B` of the gate number is the halt bit at release, with bit
zero least significant. Thus 1 is NOR, 6 is XOR, 7 is NAND and 8 is
AND. The complete input is at most `700*floor(n/2)^3+120` bits.

## Why it works

At cursor zero, records 0, 1, 2 generate 0, 2, 1 respectively. Through
sweep n the timers keep the beginning of the middle program aligned.
Each operand command at offset 12 or 22 reads the bit at phase two.
Before release each sweep writes exactly the next 45-bit program, with
both X/Y choices exchanged. None of the times depend on either input or
the choice of gate.

At sweep n the high residues with the write cursor zero form exactly
`3 ++ program ++ 3333`. In this sweep the left 3 moves the cursor to
one. The program now writes using that cursor. The four final 3s restore
zero. A [finite verification](../../../Rule30/ForwardLoomBobbinReleaseCheck.lean)
of the 64 possible full states proves that after twelve further sweeps
the residue state repeats in two sweeps and its high list is empty
exactly in the selected cases. A further sweep clears any remaining
zeros. The binary queue and phase at sweeps n+13 and n+15 agree.
If empty, the earlier date is the first exhaustion. The theorem
`exhaust` gives the exact threshold. Sum the two timer lengths and
45 program cells at each sweep through n, then the lengths of all
appendants in the twelve successive residue states beginning at the
trigger. The Python function `deadline` computes this date independently
of the full binary replay.

[Release](../../../Rule30/ForwardLoomBobbinRelease.lean) is the Lean entry
point in `Rule30.ForwardLoom.Bobbin.Fifo.Release`. Theorems `generated`,
`reads` and `command` locate the operands in the raw queue and at the
head. `exit` and `settled` prove the branch and final recurrence.
`branch` also proves the effect of replacing either or both slots
at any sweep m through n. Every alternative occurs naturally at the
same date with every other queue cell unchanged. Every continuation
from that state tests the replacement bits after n−m more complements.

This family spends its timers once. The deadline is fixed on installation.
The [permanent counter](../counter/README.md) has a separate
construction and always survives. Neither construction proves an
indefinitely reusable conditional branch, universality, or a physical
Rule 30 alarm.

```sh
lake build Rule30.ForwardLoomBobbinRelease
python3 -m research forward_loom_bobbin_release 3 8 00
python3 -m research forward_loom_bobbin_release 3 8 10
python3 -m research forward_loom_bobbin_release 3 8 00 --replace 2 10
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_release.py'
```
