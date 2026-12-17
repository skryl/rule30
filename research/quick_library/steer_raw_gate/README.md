# Six ticks per Boolean instruction, with a stationary alarm

A single raw Rule 30 cell can start an arbitrary finite chain of
**all 16 two-input Boolean operations**. At every frame the running
register is cell j. Its new operand is cell j−2. Six ordinary ticks
later, the answer is at j−4. That precise cell feeds the next gate.
Everything east of the current register can be arbitrary.

The final bit physically enters [Flare Pin](../../flare/pin/README.md). A one
breaks the period-11 heartbeat at site 2. A zero preserves it forever.
Watch for two consecutive lows from tick zero. This detector needs
no schedule. The encoder still chooses the first source contact and
the program length.

## Instruction format

Let s be the register and d the operand. The output is bit s+2d
of the four-bit opcode. Write the following ten-bit base word at
j−10 through j−1, low bits first, **plus 256d**. Bit eight of all
base words is zero, so this sets the one operand pin at j−2.

| Opcode | Function | Base | Opcode | Function | Base |
|---|---|---:|---|---|---:|
| 0 | false | 029 | 8 | s AND d | 082 |
| 1 | NOR | 03c | 9 | equality | 0eb |
| 2 | s AND NOT d | 01a | A | s | 08a |
| 3 | NOT d | 20b | B | d implies s | 0dc |
| 4 | d AND NOT s | 0dd | C | d | 20a |
| 5 | NOT s | 08b | D | s implies d | 01b |
| 6 | XOR | 0ea | E | OR | 03d |
| 7 | NAND | 083 | F | true | 028 |

All opcodes and base words in the table are hexadecimal. These
words describe the row **when each instruction executes**. Earlier
instructions also need a western preparation to bring the later
instructions into position. The general initial encoding can depend
on the entire instruction and operand list.

[Table](../../../Rule30/QuickLibrarySteerRawGateTable.lean) checks all 64
cases and all possible eastern extensions of their cones. For each
opcode the two rays at j−10+u and j−9+u have the same values on
all four inputs for every u from 0 through 5. This lets the
[installer](../../../Rule30/QuickLibrarySteerRawGateJoin.lean) solve for
a common western strip. It prescribes any desired row strictly
west of j−4 at tick six, independently of either incoming bit.
[Board](../../../Rule30/QuickLibrarySteerRawGateBoard.lean) iterates that
construction from the last gate back to the first.

## Both pins are live

[Program](../../../Rule30/QuickLibrarySteerRawGateProgram.lean) proves that
a first gate can be supplied with four initial rows differing only
at j and j−2, preserving every later command. It also proves an
arbitrary-length XOR reduction and a three-high test.

[Action](../../../Rule30/QuickLibrarySteerRawGateAction.lean) and
[Movie](../../../Rule30/QuickLibrarySteerRawGateMovie.lean) allow a diagnostic
at every frame, toggling either, both or neither of its pins. Each
edit affects the computed register while preserving the remaining
program. The stationary verdict covers every earlier tick and every
interval between interventions. For example, two AND instructions
with both operands prepared low can process an incoming s and two
diagnostic highs six ticks apart. The clock breaks exactly on 111.
An autonomous source for such later pulses remains to be found.

## A generated tag report enters the chain

[Mount](../../../Rule30/QuickLibrarySteerRawGateMount.lean) admits any chosen
source cell while preserving the source rays from that site eastward.
It needs two moving histories strictly before the appointment.
[Pool](../../../Rule30/QuickLibrarySteerRawGatePool.lean) proves those histories
are shared for all [Tidepool](../../flare/tidepool/README.md) inputs at an opening.
Then the western preparation depends on the opening and program alone.

The [Penta integration](../../../Rule30/QuickLibrarySteerRawGatePenta.lean)
uses the short [six-command example](../../penta/switch/README.md). Choose mode p
and input b. The first generated pair is b,1. By command 5 its
generated singleton has value p OR b. A low singleton causes empty
tape. At tick 7,090 the complement of this singleton enters the
first gate. The example runs AND 1, XOR 1, XOR 1.

| Tick | Site | Value for p,b = 00 | Value for p,b = 01 |
|---:|---:|---:|---:|
| 187 | 227991 | 0 | 1 |
| 1323 | 229121 | 0 | 1 |
| 7090 | 227787 | 1 | 0 |
| 7096 | 227783 | 1 | 0 |
| 7102 | 227779 | 0 | 1 |
| 7108 | 227775 | 1 | 0 |

[Result](../../../Rule30/QuickLibrarySteerRawGateResult.lean) proves the first
double low ends at tick 462,655 on a halt and the heartbeat stays
intact forever otherwise. Changing just site 227787 at tick 7090
reverses that result. Both earlier tag cells retain their ordinary
values. This is a physical output path for a selected contact of
a small family. No unbounded halt detector follows from it.

## Replay

```sh
lake build Rule30.QuickLibrarySteerRawGateResult
make orbit_fast
python -m research quick_library_steer_raw_gate 81 61 61
python -m research quick_library_steer_raw_gate 80 80 --tick 31 --site 5 --flip 0d --flip 1d
python -m research quick_library_steer_raw_gate --penta 00
python -m research quick_library_steer_raw_gate --penta 01
python -m research quick_library_steer_raw_gate --penta 01 --flip 0s
python -m unittest discover -s tests -p test_quick_library_steer_raw_gate.py
```

Each instruction token gives the hexadecimal opcode and a binary
operand. A flip uses a zero-based instruction index followed by s or d.
The replay checks the two preparatory rays, the raw cells at every
gate, the nine-cell final aperture and every clock sample through the
deadline plus 34 ticks. Lean proves the permanent quiet branch.
