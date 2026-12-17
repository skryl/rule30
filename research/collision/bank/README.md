# One read chooses the next address

A first array contains independent flags and data bits. The first set flag selects a bit from that array. **The bit written by this read chooses one of two disjoint inputs in the next table.** Its answer chooses the next entry, for as many tables as supplied. These choices can change the address of a final word in a separate memory of arbitrary length.

The orbit runs unaided from a finite patch with the same period-20 background B on both sides. A stationary detector watches sites 12 through 27 on every tick. When it first reads `0000100011100001`, the chosen bit is at site −110 and the entire memory from the selected word onward is intact. If every flag is clear, the detector stays silent forever.

## Try one extra lookup

The arguments are the flags, first-array data, final memory and any number of two-bit tables. The string 10 is a table returning 1 on address 0 and 0 on address 1.

```sh
python3 -m research collision_bank 1 0 01 10
python3 -m research collision_bank 1 1 01 10
python3 -m research collision_bank 01 01 010010 10
python3 -m research collision_bank --check
```

The first two runs differ only in the initial source field. The table, timing packets, final memory and detector are identical.

| Observation | First run | Second run |
| --- | ---: | ---: |
| Register bit at site 2739, tick 192 | 0 | 1 |
| Table writes site 2629, tick 408 | 1 | 0 |
| Arrival at memory | tick 1008 | tick 948 |
| Address in final memory | 1 | 0 |
| First detector hit | tick 4752 | tick 4596 |
| Selected bit | 1 | 0 |

The register changes the time each instruction takes. Each of the two delay packets takes 204 ticks on 1 and 180 ticks on 0. The following packet takes 192 or 180 ticks respectively. The extra sixty ticks make the register cross one more 156-cell memory word before it reaches the detector. This is the same geometry as [lookup by a computed number](../dot/README.md).

## See the write being used

A [trit](../../general/packets/README.md) carries the current bit, with state 2 for zero and state 1 for one. A set flag starts state 0 next to its own data packet. That packet loads the selected value into the register in 192 ticks. Each earlier unset flag and its data packet pass the value through in 240 ticks. Later sources cannot affect these calculations.

Each two-entry table takes 326 cells and 216 ticks. Its low entry occupies some sites from 170 through 223. Its high entry occupies some sites from 102 through 121. Changing either entry leaves the other interval untouched. The answer appears in a register at the table's left edge and immediately drives the next instruction. The old bit is at offset 9 of the incoming register. The new bit is at offset 9 of the outgoing one.

For a table entered at site j, two cells of the table start with value 1 at j − 317 and j − 312. Follow them to the right for 216 ticks. Those same moving coordinates now hold the chosen bit at j − 101 and a zero at j − 96. The outgoing register, including these cells, becomes the next address. All unread commands and memory survive the transfer.

## Longer addresses

A table may include a nonnegative integer weight. The notation `10:3` gives weight three to the same two-entry table. If the chosen answer is 1, that table adds twice its weight to the final address. Each unit of weight uses five repetitions of a delay packet. The answer remains in the register throughout.

For the first set flag at index k, start the address at 4k. Add the indicated contributions for the tables and add one more if the last register bit is 1. With no tables this selects address 4k or 4k + 1 directly from the first bit read. The Python and JavaScript generators use only the input lengths and weights to position the fields and bound the replay.

```sh
python3 -m research collision_bank 1 0 0101 10:1 10
python3 -m research collision_bank 1 1 0101 10:1 10
```

The first example reads addresses 0, 1 and finally 2. The second reads 1, 0 and finally 1. The two final reports occur at ticks 9768 and 9612. In both runs the register itself chooses the two table entries before reaching memory.

## Verification and replay

| File | Lean guarantees in `Rule30.Collision.Branch` |
| --- | --- |
| [CollisionBranch](../../../Rule30/CollisionBranch.lean) | `independent`, `activate` and `next` check every command and separate the two inputs to each table. |
| [CollisionPath](../../../Rule30/CollisionPath.lean) | `cost` checks the address arithmetic and `through` passes an arbitrary number of unselected source packets. |
| [CollisionBank](../../../Rule30/CollisionBank.lean) | `exteriors`, `inputs`, `word`, `branch`, `arrival`, `select`, `lookup` and `silent` prove the layout, autonomous selection, exact first report, suffix preservation and permanent silence. |
| [CollisionHandoff](../../../Rule30/CollisionHandoff.lean) | `field`, `checkpoint` and `handoff` locate each table at tick zero, track every intermediate result and prove that its moving cells are rewritten. |

The [browser replay](../../../docs/collision-bank.mjs) exports `bankExamples`, `bankSeed(options)` and `bankReplay(options)`. Each example uses a period-20 tail on both sides. The detector receives only the simulated cells and an input-size bound. Register checkpoints are collected separately after the stationary scan.

This is one pass through a finite list of records. The register can select another entry at every table. At the final array it is timing that selects which word passes the detector. Reusing that final word as a new address and revisiting the same records with their updated contents remain open.
