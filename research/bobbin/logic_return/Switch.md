# Reading a rewritten operand on the five-rule machine

One instruction updates a register `b` with **any two-input Boolean
gate** `g(b,d)`. The second operand `d` is stored in the machine at
the start of that instruction. Before it can be read, the register
rewrites its physical representation. The rewritten symbols select the
second half of the operation. Its result becomes the register used by
the next instruction.

There are two compilers for a finite instruction list.

* The binary compiler runs the original five Bobbin appendants. With
  the final test enabled, its queue empties exactly for a true final
  register. A false result survives forever.
* The Rule 30 compiler runs the same register operations. Two ordinary
  adjacent cells show the register and operand. A stationary detector
  checked on **every tick** fires exactly when the corresponding binary
  source empties. The initial register changes only a 122-cell region.
  The compiler takes the instruction list directly. Its proof follows
  register updates and does not simulate all pops of an arbitrary
  Bobbin tape.

Both compilers need the finite list in advance. Neither supplies its
own next instruction indefinitely. The bit register gives a finite
fold. An independently evolving payload can grow, but there is no
unbounded instruction loop using that payload as a queue yet.

## What the binary source does

Number each high by its position modulo five. At a checkpoint the next
write is at residue 4. The register is encoded twice, as `4 … 2` for
zero or `2 … 4` for one. The two operand highs use the same encoding
inside the register. All other stored words at this checkpoint are
independent of these two live bits, given the gate, continuation and
payload.

```text
register    operand           independent data       operand   register
  !b   …      !d        …          W         …          d   …      b
                 ↓ 22 ordinary sweeps
           T_b(!d)      …         T_b(W)     …       T_b(d)
                 ↓ 22 ordinary sweeps
 !g(b,d)       …              T_d(T_b(W))              …        g(b,d)
```

In this diagram a bit zero means residue 2, and one means residue 4.
A sweep consumes exactly the bits present at the beginning of that
sweep. No adapter or operand is inserted during execution.

| Old bit b | T_b(2) | T_b(4) | New operand words if d=0 | New operand words if d=1 |
| --- | --- | --- | --- | --- |
| 0 | 224 | 2 | 2 and 224 | 224 and 2 |
| 1 | 42 | 4 | 4 and 42 | 42 and 4 |

For example, with both register and operand high, the first half
rewrites the two inner symbols into `42` and `4`. The second half
consumes those exact descendants. For NAND it emits the register pair
`4 … 2`. The two substitutions also apply independently to every
symbol of the payload. Their order matters.

The [basic substitution](../../../Rule30/BobbinLogicTailSwitch.lean)
and [two input highs](../../../Rule30/BobbinLogicTailRail.lean)
preserve a common phase history across arbitrarily many data symbols.
A [fixed word](../../../Rule30/BobbinLogicTailEmit.lean) can emit any
digit or the complementary bit. There is also a
[unary count input](../../../Rule30/BobbinLogicTailSwitchCount.lean)
with lengths n and 4n on the two sides, for n = 5k or 5k+1.

The [paired output](../../../Rule30/BobbinLogicTailSwitchPair.lean)
gives five words for each branch. Each word emits its specified digit
on one branch and disappears on the other. Concatenation can therefore
print two arbitrary alternatives, even of different lengths. These
words install the adapters needed by the
[second selector](../../../Rule30/BobbinLogicTailSwitchNest.lean).
The loader prepares the two possibilities for each bit. It does not
run the register to select a path.

[Nest.report and Nest.rewritten](../../../Rule30/BobbinLogicTailSwitchMachine.lean)
give the complete source state at every instruction and half-instruction
boundary. The [final test](../../../Rule30/BobbinLogicTailSwitchHalt.lean)
uses an empty payload and spends another 22 sweeps to consume the
last register. It emits no highs for true or one residue-2 high for
false. One further sweep removes all remaining lows in the true case.
The false case lies in a sector where every sweep produces a high.

The binary word is extremely large. Each future instruction appears
inside prepared alternatives for preceding instructions. An exact
concatenation graph shares repeated pieces of the binary input and
applies the five original appendants to all bits at their real command
positions. No source checkpoint is used to edit the tape.

## What the Rule 30 orbit does

The [physical compiler](../../../Rule30/BobbinLogicTailSwitchAlarm.lean)
uses the [four-state wheel](../../general/grid_revisit/README.md).
Eight sections independently load the operand, changing the physical
state from b to 2b+d. The next eight implement the complete four-entry
truth table. The first eight are independent of the gate. The second
eight are independent of the operand. The 122-cell launch encodes b.
The west exterior is alternating with ones on even sites and the east
exterior is zero. The program is installed by inverse propagation
before time zero. Individual western cells can depend on multiple
instructions.

For instruction i, starting at zero, the following are
[actual samples](../../../Rule30/BobbinLogicTailSwitchTrace.lean) on
the same row evolution as the alarm. Set N to the number of
instructions, D = 42352N+6106, and P = 10 floor((11(D+147)+49)/10)+118.

| Tick | Site | Contents |
| --- | --- | --- |
| 42352i+35 | P+2052+14960(N−i) | Complement of the incoming register |
| 42352i+21211 | P+2051+14960(N−i)−7480 | Complement of that register |
| Same tick | Next site to the right | Complement of the independent operand |
| 42352N+1393 | P+1542 | Final register |

The alarm needs none of these samples. It tests one fixed 193-bit word
at sites −194 through −2. Its only possible hit is at
D + 68 floor((11(D+147)+49)/10) + 158. The proof covers every tick,
including after that date. Restricting the binary compiler to its
terminal test, this detector fires if and only if the original five
appendants exhaust their tape.

## Replay

A hexadecimal truth table m uses bit 2b+d as the output. Each token
has the table followed by the operand. For example `71 61` runs NAND
with 1, then XOR with 1. Starting at 1, the register goes to 0 and
back to 1. The exact binary compiler uses 13,729,825,973,019 input bits
and reaches the empty tape within 615,673,561,529,424 commands. An
AVX-512 replay reads the adjacent pairs as decoded values
`01, 11, 00, 01` and the result as 1.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail_switch 1 71 --payload 001
python -m research.bobbin.logic_return.bobbin_logic_return_tail_switch 1 71 61 --halt --physical gates
python -m research.bobbin.logic_return.bobbin_logic_return_tail_switch 0 71 --halt --physical alarm
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_switch
```

The gates replay keeps the part of the initial row needed through the
last register sample. The alarm replay builds the larger terminal
receiver and samples the scheduled date and its two neighboring ticks.
Build `orbit_fast` and `hidden_tile_pin` before the physical replays.
For the one-instruction `71` run, full AVX-512 replays starting at
0 and 1 gave the same scheduled date, tick 3,684,576. Only the run
starting at 0 matched at that tick. Neither replay matched one tick
earlier or later. The all-time statement comes from Lean.
