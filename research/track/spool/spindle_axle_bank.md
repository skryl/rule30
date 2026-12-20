# A generated controller and an independent Boolean program

The [eight-phase adapter](spindle_axle.md) emits a physical bit `b` that says whether
a chosen letter is at the front after one command. A second bank on the same
Rule 30 row now executes any finite list of operations
`b ← f(b,d)`. Each operand `d` occupies independent sites. The entire program,
including its operands, can be installed without knowing the generated bit.
A stationary detector reports exactly the final register value.

The fixed construction uses the actual eight-rule payload. For input `x`,
[Fixed.start](../../../Rule30/TrackSpoolSpindleAxleBankFixed.lean) gives all the
scheduled source projections of the first command, the next-letter test,
every Boolean operation and the stationary result on one row. The Boolean
program can have arbitrary finite length. Further eight-phase commands
still need separately supplied boards. Recurrent visits to the bank restore
the original register at the same point in the program. General mutable
queue feedback and a halt detector for that queue remain open.

## The 16 operations

In a record such as `61`, the first digit is a hexadecimal truth table and
the second digit is the operand. Bit `2*b+d` of the table is the next register.

| Table | Result | Table | Result |
|---|---|---|---|
| 0 | 0 | 8 | b AND d |
| 1 | NOR | 9 | XNOR |
| 2 | (NOT b) AND d | A | d |
| 3 | NOT b | B | (NOT b) OR d |
| 4 | b AND (NOT d) | C | b |
| 5 | NOT d | D | b OR (NOT d) |
| 6 | XOR | E | OR |
| 7 | NAND | F | 1 |

The register travels as state 0 or 1 of a three-state signal. Intermediate
commands may use state 2. Command A swaps states 0 and 1, B swaps 1 and 2,
and M maps states `0,1,2` to `1,2,1`. These command letters are separate
from the hexadecimal table identifiers.

```text
incoming register
  → guard → 2 commands → operand → 6 commands → next register
    12 t     432 t       216 t       1296 t
    20       652         326         1956 sites
```

Only the two and six command fragments depend on the opcode. The operand
is A for zero or M for one. Its site 116, counted from the western edge,
is literally `d`. Changing the input can alter other sites inside that
326-site operand slot. The two input words agree everywhere else.
[Bank.table and Bank.all](../../../Rule30/TrackSpoolSpindleAxleBank.lean)
check the complete truth table and coverage of all binary Boolean functions.

## Reading and changing a generated register

Use the moving coordinate `j` for ordinary site `j+t` at time `t`.
A record entered at `(j,t)` takes 1956 ticks and shifts the coordinate by
−2954. The raw register is at `j+8`, and the operand is at `j−882`
both initially and when visited. The guard at time `t+2` has a raw
complement of the register at moving coordinate `j+4`.

Changing just that guard cell changes the register delivered to the
following logic. The rest of the computation runs under unmodified Rule 30.
The resulting value is exactly the result of applying the remaining program
to the changed bit. Even the last guard has this property. At the first
pass the detector at ordinary site zero sees the vertical pattern `0100`
at some time exactly when this changed final bit is one. A separate
one-cell edit at the source changes the bit delivered to the whole bank.

* [BankRepeat](../../../Rule30/TrackSpoolSpindleAxleBankRepeat.lean)
  proves the physical reads and suffix response for every visit. The
  return interval is a power of two set by the blank eastern bound and
  the last bank site.
* [BankAlarm](../../../Rule30/TrackSpoolSpindleAxleBankAlarm.lean)
  and [BankInput](../../../Rule30/TrackSpoolSpindleAxleBankInput.lean)
  prove the stationary response to first-pass guard and source edits.
* [BankProgram](../../../Rule30/TrackSpoolSpindleAxleBankProgram.lean)
  combines the actual source command, generated bit, independent operands
  and all recurrent visits without replacing the row.

## Replay

From the repository root, with the accelerated orbit runner built, run

```sh
python -m research.track.spool.spindle_axle_bank 00100 101 61 E0 81
python -m research.track.spool.spindle_axle_bank 00100 101 61 E0 81 --change 1
python -m research.track.spool.spindle_axle_bank 00100 1 60 --detector
```

The first example generates one, XORs with one, ORs with zero and ANDs
with one. The four register readings are `1000`. Flipping the second
guard gives `1011`, with a final one. Register readings precede their
own guard edits. Use `--change -1` to flip the generated source cell.

The shorter third example reaches `0100` at site zero ending at tick
538498. Its guard flip suppresses that occurrence. The
[replay](spindle_axle_bank.py) calculates the finite observation cone
through the detector cutoff. Lean includes the alternating western cap
and proves permanent exclusion on negative inputs.
