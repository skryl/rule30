# A generated X/Y operand selects a continuation

Choose two arbitrary binary Bobbin tapes x and y, a starting bit a
and a deadline of n sweeps. One X/Y record holds the bit. Each of the
first n sweeps complements it. The bit **at the deadline** determines
the entire continuation. X selects x, Y selects y. The appendants
remain `10000,00100,01000,0,00110` throughout.

After n+8 sweeps the full residue FIFO equals that of the chosen input,
including its write cursor. After n+9 sweeps the binary queue and phase
equal those of a fresh run just after reading that input. From there
all commands agree. Either target may be empty. Their lengths need
not agree. Changing the initial bit exchanges X and Y at just one
record and changes no other part of the initial program.

## A permanent counter or actual exhaustion

Take x to be the [counter](../counter/README.md) initialized
to 11, y to be empty and n = 1. The same 3,497,490-bit installation
works with either value of the one selector record. Command indices
start at zero.

| Initial command 3,497,437 | Generated command 6,994,907 | Result |
|---|---|---|
| 0 | 1 | Queue empty at 16,967,850 |
| 1 | 0 | First counter reading starts at 16,694,514 |

The second run reads 11, 00, 01, 10, 11 and repeats indefinitely.
Four counter sweeps restore the whole queue and phase after 81,690
commands. The first run genuinely exhausts. Both execute ordinary
source commands with no intervention.

[SwitchCounter](../../../Rule30/ForwardLoomBobbinSwitchCounter.lean) proves
`exhaustAt`, `running` and `increment` for every initial
counter array and every deadline. The selector can start a permanent
counter or halt. Its decision happens **before** counting. The running
array has no instruction that would test it again.

## How one generated record changes the program

Use the [release timers](../release/README.md) on the
left and right. In the middle put the two banks of a single passive
program, the selector record and a final control record. For odd n
exchange digits 1 and 2 in the program and control at installation.
Only the operand keeps the given starting bit. Before release the
whole middle is renewed at each sweep, with 1 and 2 exchanged.
All command dates up to and including the operand read at release
are independent of a.

At the deadline the [residue FIFO](../fifo/README.md) is
`3 ++ program ++ [A,1,3,3,3,3]` at write cursor zero. A = 1 for X or
2 for Y. The leading 3 changes the first program cursor to one. While
the program restores each cursor it receives, the two alternative
suffixes evolve as follows.

| Operand | First suffix output | Second suffix output | Seven cursors entering the program |
|---|---|---|---|
| X | 33 | empty at 2 | 1, 0, 2, 2, 2, 2, 2 |
| Y | 23 | 1 at 1 | 1, 0, 1, 1, 2, 2, 2 |

In the Y case the remaining 1 becomes 3 and then disappears, moving
the next cursor to two. Both control paths have vanished by sweep
seven.

For each target state use [Exact](../exact/README.md)'s
`key` from cursor two, a string over digits 2 and 3. Encode each key
digit by the corresponding [packet](../../../Rule30/ForwardLoomBobbinSwitchPacket.lean).
The four packets have lengths 69 and 49 for X, 87 and 77 for Y.
Each packet returns every cursor of both histories unchanged. Over
seven sweeps it emits exactly the key digit on its own history and
nothing on the other. Concatenating the two banks leaves exactly the
selected key, ready to write the target FIFO on sweep eight.

The packet search used the two five-cursor histories after the first
two sweeps. It traced silent paths from the pair of initial histories
and back to that pair, joined by one output edge. To lift each path
to passive digits, read 1 at the front cursor to advance the second
cursor. Read 0 or 2 to write its value plus two or one respectively.
Ending the second cursor at zero closes the packet. The kernel check
verifies the resulting seven-sweep words directly.

If x and y together contain H high bits, the installation uses at
most `10*(70*floor(n/2)^3+5)+35+435*(5*H+8)` binary cells. The
construction spends a finite program once. Reapplying this compiler
to a fresh target requires a new installation. There is no proof
of an indefinitely reusable conditional instruction, universal
computation, or an alarm in the Rule 30 evolution.

## Reproduction

The following short example chooses between `10000`, which repeats,
and `0001`, which drains. At command 9,747 the generated selector
chooses the continuation. The diagnostic changes just that record
one sweep earlier.

```sh
python3 -m research forward_loom_bobbin_switch 3 1 10000 0001
python3 -m research forward_loom_bobbin_switch 3 0 10000 0001
python3 -m research forward_loom_bobbin_switch 3 1 10000 0001 --replace 2 0
python3 -m unittest discover -s tests -p 'test_forward_loom_bobbin_switch.py'
lake build Rule30.ForwardLoomBobbinSwitchCounter
```

In `Rule30.ForwardLoom.Bobbin.Fifo.Switch`, [Run](../../../Rule30/ForwardLoomBobbinSwitchRun.lean)
locates the raw phase-two operand at every pass. [Switch](../../../Rule30/ForwardLoomBobbinSwitch.lean)
proves `run` for arbitrary destination FIFO states and `continuation`
for every later binary queue and phase. `branch` also covers the
diagnostic. Every alternative generated value is obtainable naturally
at the same date and changes only the one X/Y slot. The separate
[release gates](../release/README.md) choose exhaustion
directly using two generated operands and any of sixteen truth tables.

[Cross](../cross/README.md) reuses the decoder proof to
branch on any two-input predicate or one addressed entry of an
arbitrary generated row.
