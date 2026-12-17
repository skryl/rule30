# A side bit survives two-register updates and takes the next write

The two [Duet registers](../duet/README.md) return to **the same 42-bit
word after every instruction**. A bit five cells beyond that word
stores the NAND result. It survives an arbitrary number of additions
on the registers. An AND reads it back into one register, and a later
write replaces the side bit with the complement of the AND.

Each operation uses the real physical cells on a single Rule 30 orbit.
An infinite cyclic program needs no supplied stopping time. A finite
program can hand the stored bit to the stationary 01 detector, with
arbitrary Duet and accumulator programs in between.

## A changing register writes the next operand

```sh
python3 -m research watch_vault 0,1 --rounds 5
python3 -m research watch_vault 0,1 --rounds 5 --and-change 1
```

Each command has a nonnegative wait and a one-bit argument. This
example repeats one command forever. Every 748 ticks the controller
moves 264 sites left. At each start the low register is zero and the
high register is one. The entire low word is 0xfc80073757.

| Tick | Site | Reading | Ordinary | Comparison |
| ---: | ---: | --- | ---: | ---: |
| 0 | 47 | Initial side bit | 0 | 0 |
| 224 | −36 | First AND | 0 | 0 |
| 748 | −217 | First stored NAND | 1 | 1 |
| 972 | −300 | Second AND | 1 | 0 |
| 1,122 | −360 | AND after five additions | 1 | 0 |
| 1,496 | −481 | Second stored NAND | 0 | 1 |
| 1,720 | −564 | Third AND | 0 | 1 |
| 2,244 | −745 | Third stored NAND | 1 | 0 |

The comparison switches **only the actual AND cell** at tick 972.
Both paths reset both registers. Their next stored bits differ, and
so do every later AND and every later stored bit. The proof covers
any positive AND in the loop and every fixed waiting length.

## The read and write

At the start of any instruction put the moving origin at x. Write H
for the side cell at x+47. The register cells at x+4 and x+36 hold
the two low digits of 2. A command d,b makes
`k = 8d + 2(1−b)` additions. After j additions, at tick 30j and
origin x−12j, the two registers hold `(2+j) mod 4`.

Let y be x−12k. The following offsets are measured from the start
of this instruction.

| Tick | Site | Value |
| ---: | ---: | --- |
| 30k | y+36 | Argument b |
| 30k+224 | y−36 | H AND b |
| 30k+374 | y−96 | H AND b after five further additions |
| 30k+748 | y−260 | Low register reset to zero |
| 30k+748 | y−228 | High register reset to one |
| 30k+748 | y−217 | New side bit NAND(H,b) |

The new origin is y−264. A later command uses this side cell directly.
The proof applies to arbitrary finite lists and to infinite repetition
of any chosen nonempty list.

A second comparison changes a cell outside all three observed sites.

```sh
python3 -m research watch_vault 1,1 --rounds 3
python3 -m research watch_vault 1,1 --rounds 3 --switch 0
```

The high register at site −192, tick 614, still holds zero. Switching
site −177 alone changes what gets stored at site −313, tick 988, and
reverses the next AND at tick 1,452.

## A stationary exit

```sh
python3 -m research watch_vault 1,1
python3 -m research watch_vault 1,1 --change 0
python3 -m research watch_vault 0,0 1,1 --ops '1?'
python3 -m research watch_vault 0,1 --initial 1 --map 1230 --ops '1?'
```

In the first example the initial memory is zero at site 13631. The
registers perform eight additions. At tick 464 the AND cell at site
13452 is zero. At tick 988 the stored bit at 13271 is one. At tick
34172 site 2 receives that one and the **first** 01 is at 34173. The
second run changes only the initial memory cell. It stays silent
forever.

The finite program uses one period-155 left wall and blank right
background. The final read takes 224 ticks. The Duet cycle and turn
take 410 more and put the stored bit in the low register, with the
high register zero. Any additional Duet tables follow. The ordinary
guarded twelve-cell return delivers the low bit to the stationary
accumulator. The cyclic program uses a left tail that can depend on
the command list and a moving reader.

## Encoding and verification

Start the payload one site right of the origin, low bit first.

```python
0x2FB2EFA90FC80073757 | initial << 46 | extra << 74
```

The nonnegative extra word is arbitrary. One addition is the Duet
twelve-cell crossing. The AND uses 44 pulses from the integer
15370989546879, low bit first, then six crossings. Five individual
additions preserve the high answer at their end. The write uses the
same 44 pulses followed by eleven crossings in one block. Inverse
columns compile the controller into the initial row. The replay
calculates the physical orbit with the ordinary Rule 30 update.

Import `Rule30.WatchVaultDecisive` and open
`Rule30.Watched.Control.Motion.Vault`.

* `Slot.kept`, `Slot.transfer` and `View.written` check the prefix
  transitions for all higher data. `encoded` and `input` give the
  literal one-cell assignment.
* `record`, `visits`, `computed` and `recurring` prove the reads,
  writes and all intermediate two-register increments.
* `fixed` and `programmed` supply the two tail conventions.
  `handoff`, `schedule` and `accepts` prove the release and exact
  stationary test.
* `retrieving`, `writing`, `lasting`, `decisive`, `hidden_switch` and
  `one_shot` give the single-cell comparisons.

The externally stored bit lives beyond the register word, but the
established storage bound is still finite. The command list and
waiting lengths are fixed in advance. A general unbounded-memory
interpreter remains open.
