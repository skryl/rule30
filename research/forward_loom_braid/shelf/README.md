# Run a program in series, then replay all its gates together

[Braid](../overview/README.md) carries an accumulator and a pin.
A gate reads their physical cells and writes the result back to the
accumulator of the next packet. Here a program of any finite length
leaves **one independently readable gate per instruction**. On common
later rows all those gates execute simultaneously, with their actual
operands and answers. Both exterior backgrounds are blank.

## Watch two gates at tick 6144

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_braid_shelf
python3 -m research forward_loom_braid_shelf --replace 01
python3 -m unittest discover -s tests -p test_forward_loom_braid_shelf.py
lake build Rule30.ForwardLoomBraidExample
```

The example starts with XOR(1,1). Its answer goes through 511
identity turns before reaching a NAND with a fresh 1. At that moment
the entire first XOR has returned on the right.

| Input tick | Gate | Register site | Pin site | Input pair | Answer tick | Answer site | Answer |
|---|---|---|---|---|---|---|---|
| 0 | XOR | 8 | 0 | 11 | 12 | −2 | 0 |
| 6144 | XOR again | 6152 | 6144 | 11 | 6156 | 6142 | 0 |
| 6144 | NAND | −5112 | −5120 | 01 | 6156 | −5122 | 1 |

The second command changes just site 6152 after sampling tick 6144.
The older XOR now gives 1. The newer NAND still gives 1. This is an
intervention test. The ordinary trajectory has no edits.

[Example.demo and Example.demoChanged](../../../Rule30/ForwardLoomBraidExample.lean)
prove both runs, including the short return of the exact first
31-site word 1153558459, low bit first. The replay checks the control
cells, inputs and full output packets of every intervening turn.
`--first` and `--second` select opcodes 0 through 15. `--bits` supplies
the initial register and the two pin values. The replay seeks the
first complete return in whole turns for that initial record, so the
timing can change substantially.

## What is stored

A record begins 22 cells to the west of its pin and ends eight cells
to the east. In physical coordinates with pin site j, the register is
at j + 8. Twelve ticks later the new register is at j − 2 and the new
pin at j − 10. The gate reads bit `2*A+B` of its opcode on inputs A
and B. Every gate has the same timing.

Let A₀ be the initial register. For arbitrary operations fᵢ and pin
bits Bᵢ, the serial computation is

```text
Aᵢ₊₁ = fᵢ(Aᵢ, Bᵢ)
```

A compiler inserts identity operations to keep each answer alive until
the next requested gate. It only needs the operations and pin bits.
Both settings of A₀ use the same control cells. They differ at exactly
site 8. An input program may contain any number of distinct operands.
For instance, setting every opcode to 10 writes Bᵢ directly, allowing
all the simultaneous answers to be chosen independently.

## Why all records return together

Measure each location by its physical site minus time. In these
coordinates every turn of the live computation moves 22 places west.
The rightmost occupied coordinate is at most 8. A cell toggles under
control of the two cells immediately to its east, so the first d cells
from that right edge all return after 2ᵈ ticks. This is the
[dyadic return](../../../Rule30/Cascade.lean) also used in the
[NAND pair archive](../../general/nand_pair/README.md).

One conservative schedule selects turn numbers

```text
K(0)   = 0
K(i+1) = K(i) + 2^(31 + 22 K(i))
```

At tick T = 12 K(n), for every i through n simultaneously, the record
has pin location **j = T − 22 K(i)**. These records are disjoint. The
entire region covering the old records comes back while the newest
serial gate occupies a fresh region on the west. At T + 12 all the
physical answers are ready. Delays in the general theorem grow as a
tower. The two-gate replay uses a much shorter verified instance.

For the finite program ending at instruction n, the initial patch
lies between −22 K(n) − 22 and 8 inclusive. The whole array executes
again every 2^(31 + 22 K(n)) ticks, advancing east one site per tick
between returns. Individual cells can change in between.

## Testing independent writes

At a common checkpoint, change either input of any subset of records
by flipping its physical register or pin cell. Twelve ticks later every
gate uses those new inputs. Subsequent common returns retain the edits.
Replacing the whole 31-cell record can also change the opcode and next
pin. During the growing construction, changing older records keeps
the rest of the serial computation intact.

These tests distinguish the active computation from the archive.
The serial accumulator passes its result to the next gate. Changing
a returned copy later has no effect on that advancing calculation.
The archive has unbounded capacity across the family, while the live
writer still has bounded memory. The reader uses a prescribed location
and time. Neither random access by the live writer nor an intrinsic
halt signal follows.

## Lean references

The namespace is `Rule30.ForwardLoom.Braid.Shelf`.

| File | Main checks |
|---|---|
| [Tape](../../../Rule30/ForwardLoomBraidTape.lean) | Infinite control installation and live turns |
| [Station](../../../Rule30/ForwardLoomBraidStation.lean) | Independent 31-cell gate and direct inputs and output |
| [Shelf](../../../Rule30/ForwardLoomBraidShelf.lean) | All earlier gates reappear, disjoint, at each checkpoint |
| [Rewrite](../../../Rule30/ForwardLoomBraidRewrite.lean) | Older edits persist and leave the continuing writer intact |
| [Program](../../../Rule30/ForwardLoomBraidProgram.lean) | Arbitrary logical gate sequence, including identity padding |
| [Store](../../../Rule30/ForwardLoomBraidStore.lean) | Finite seed, blank exteriors, repeated execution and independent input tests |
| [Example](../../../Rule30/ForwardLoomBraidExample.lean) | 6156-tick ordinary and changed runs |
