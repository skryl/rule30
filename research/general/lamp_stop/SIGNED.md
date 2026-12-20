# The register chooses addition or subtraction

One bit arriving from the previous instruction can make **the same word**
increment or decrement. At the end, a gate of your choice combines
direction and final carry into the next register bit. The installer
encodes both options. It never computes which branch to take.

Try a loop on four zeros. The native runner selects AVX-512 where available.

```sh
make orbit_fast
python -m research.general.lamp_stop.borrow_chain adjust=0000 --laps 4
python -m research.general.lamp_stop.borrow_chain adjust=0000 --laps 4 --flip 2
python -m unittest tests.python.general.test_lamp_stop_borrow_signed
```

Words print least significant bit first. Each lap takes 48 ticks.
The control starts high.

| Lap | Entry site of the bit | Input | Action | Result | Carry into next lap |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 | 0000 | +1 | 1000 | 0 |
| 1 | −33 | 0000 | −1 | 1111 | 1 |
| 2 | −67 | 0000 | +1 | 1000 | 0 |
| 3 | −101 | 0000 | −1 | 1111 | 1 |

At tick 96, toggling just site −67 after reading it reverses the
remaining choices. Without the diagnostic the runner never touches the
row. It constructs only the part of the infinite supply needed for the
requested number of laps. The supply for any longer run agrees there.

## Programming the exit gate

Write `low,high,opcode=bits`. The incoming register chooses the low
setting at zero and the high setting at one. A setting is twice the
direction plus the enable.

| Setting | Direction | Action | Final carry |
| --- | --- | --- | --- |
| 0 | 0 | Copy | 0 |
| 1 | 0 | Subtract 1 | 1 for zero |
| 2 | 1 | Copy | 0 |
| 3 | 1 | Add 1 | 1 for the largest word |

The opcode is an integer from 0 through 15. The next bit comes from
position `2*direction + carry` in its binary expansion, counting from
the low bit. Opcode 10 copies carry, 12 copies direction and 6 takes
their XOR. The shorthand `adjust=` means `1,3,10=`.

Here a [test for two](CHAIN.md) chooses the direction and a test for
one receives the carry.

```sh
python -m research.general.lamp_stop.borrow_chain two=010 1,3,10=1111 one=10 --stationary
python -m research.general.lamp_stop.borrow_chain two=010 1,3,10=1111 one=10 --stationary --flip 1
```

The unedited control trace is `1111`. Adding one to fifteen wraps to
zero and the [stationary detector](DOCK.md) fires at tick 24,745.
Toggling one generated bit after its sample at tick 68, site 3785,
switches to subtraction. The result is fourteen, the trace is `1100`
and the detector stays silent. This installation knows the duration
of the finite list. The repeating installation has no terminal detector.

## What the cells do

Let the control start at site j+1 and measure ticks from the beginning of
the instruction. Read pairs as digits from 0 through 3. The first 17
incoming digits set eight staggered pairs. A pair starting with one
acts identically for either value of its second bit, so 10 and 11 share
the label 2. This leaves four relevant states.

| Direction | Current carry | Eight pair labels |
| --- | --- | --- |
| 0 | 0 | 00122012 |
| 0 | 1 | 00122021 |
| 1 | 0 | 00020202 |
| 1 | 1 | 00000202 |

Encode input zero as `3313` and one as `0000`. Every four digits,
direction g stays fixed and a borrow h acts on the adjusted bit
`u = q XOR g`. The new carry is `h AND NOT u`. Complementing before
and after ordinary subtraction implements addition. With t = 17 + 4i,
the following samples come directly from the row for bit i.

| Tick | Site | Cell |
| --- | --- | --- |
| t+3 | j+2−t | u |
| t+9 | j+2−t | g |
| t+9 | j+5−t | u XOR h |

The XOR of the last two cells reads out the result. The runner also
samples all eight pairs after the word to read direction and final
carry independently. Eight final digits apply the opcode and reset
seven pairs to common values. This lets the next block be routed
without knowing either outgoing bit. At T = 32 + 4n for n input bits,
the new control is at site j + 15 − T.

## What repeats

A mixed program compiles to a finite body and a list of exit pair
states. Each next block of the supply is obtained by running the
previous block backwards through those states and saving the updated
states. This is ordinary encoding before the run. Every nonempty body
gives an eventually periodic western background shared by both initial
controls. The program and its literal operands repeat. The output word
is visible to a reader, but only the new **single bit** becomes part of
the next instruction's input. Reusing the whole rewritten word remains
open in this construction.

## Lean proofs

The files share the prefix `LampStopBorrowSigned`.

* [Circuit](../../../Rule30/LampStopBorrowSigned.lean),
  [physical samples](../../../Rule30/LampStopBorrowSignedRead.lean)
  and [arithmetic](../../../Rule30/LampStopBorrowSignedArithmetic.lean)
  handle arbitrary widths, including zero.
* [Entry](../../../Rule30/LampStopBorrowSignedStart.lean) and
  [exit](../../../Rule30/LampStopBorrowSignedFinish.lean) verify the
  sixteen pairs of settings and all sixteen gates.
* [One instruction](../../../Rule30/LampStopBorrowSignedInstruction.lean),
  [mixed programs](../../../Rule30/LampStopBorrowSignedProgram.lean),
  [finite alarm](../../../Rule30/LampStopBorrowSignedRun.lean) and
  [infinite loop](../../../Rule30/LampStopBorrowSignedLoop.lean)
  give the full interfaces on ordinary Rule 30 rows.
