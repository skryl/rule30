# Running a Boolean program in Rule 30

[Register.computer](../../../Rule30/Register.lean) verifies a two-bit machine
on one autonomous orbit. Choose any finite list of instructions. Each
one takes the two existing register bits as its inputs, writes its result
to the second bit and updates the first according to the table below.
At every instruction boundary all eight physical data cells have the
correct encoding and the remaining instructions are ready to run.

```sh
python3 -m research register --search
python3 -m research register --gates 76e8a 11
python3 -m research register --nand 11010011
```

The second example starts with both bits high and runs NAND, XOR, OR,
AND and projection onto the first input. The third folds NAND over a
sequence, using a new operand for each gate. Both demos simulate the
finite light cone of the original row.

## Run a 56-instruction program

[Play the program](https://rule30.computer/) or sample every instruction
from a single initial configuration locally.

```sh
python3 -m research register --gates 69693CA02185B72D8F2E14B8672847B186A2C6C86CADB85E2674B6C8 11
```

Read B after each instruction, excluding tick zero. Every eight bits give
one ASCII character, most significant bit first.

| Instructions | Last tick | Output bits | Character |
| --- | ---: | --- | --- |
| `69693CA0` | 27 | `01010010` | R |
| `2185B72D` | 82 | `01010101` | U |
| `8F2E14B8` | 137 | `01001100` | L |
| `672847B1` | 188 | `01000101` | E |
| `86A2C6C8` | 226 | `00100000` | space |
| `6CADB85E` | 273 | `00110011` | 3 |
| `2674B6C8` | 316 | `00110000` | 0 |

[Serial.message](../../../Rule30/Print.lean) proves the physical output at all 56 checkpoints.
The program encodes the message. Its first eight instructions reset the
registers to `00`, so changing the initial pair can only affect the first
byte. The transcript belongs to the observer. The machine has no access
to previously printed characters.

## Two bits and a program

Number sites in the frame moving one cell left per tick. At tick $t$,
coordinate $j$ is physical site $j-t$. The row at coordinates 1–8
is `10a1aa0b`, where $a$ and $b$ are independent inputs. To the
right are zeros. To the left are a finite program and the fixed
period-28 [carrier](../../../Rule30/Carrier.lean). A pulse with digit $u+2v$
sets coordinates $-1,0$ to $u,v$ at the intended tick.

The instruction number is the hexadecimal truth table for $f$,
with the output for $(a,b)$ stored in bit $a+2b$. All entries write
$f(a,b)$ into register $b$.

| Code | Result | New $a$ | Pulses |
| --- | --- | --- | --- |
| 0 | 0 | 0 | `120122` |
| 1 | NOR | 0 | `000122` |
| 2 | $a\land\neg b$ | 0 | `0120122` |
| 3 | $\neg b$ | $a$ | `22` |
| 4 | $\neg a\land b$ | 0 | `22000122` |
| 5 | $\neg a$ | 0 | `0101122` |
| 6 | XOR | $\neg a$ | `2` |
| 7 | NAND | 0 | `0332222` |
| 8 | AND | 0 | `2000122` |
| 9 | XNOR | $\neg a$ | `222` |
| A | $a$ | 0 | `0131222` |
| B | $b\Rightarrow a$ | 0 | `20332222` |
| C | $b$ | $a$ | `2222` |
| D | $a\Rightarrow b$ | 0 | `012222` |
| E | OR | 0 | `0003322` |
| F | 1 | 0 | `12222` |

[The search](register.py) follows all four inputs simultaneously.
For each joint state try each of the four pulses and memoize the
result. [The run](../../../results/register.json) visited 7,360 joint states
and found 36 actions returning all four inputs to the code. Prefer
an action that clears the first bit, then a short pulse sequence.
The Lean kernel checks the selected table independently. The
exhaustiveness counts are experimental.

## Compiling the pulses

Write $z_j(t)$ for the moving coordinate. Then

$$
z_j(t+1) = z_{j-2}(t) \oplus (z_{j-1}(t)\lor z_j(t)).
$$

No cell of positive coordinate can influence the pulses. To compile
a sequence of $N$ pulses, choose the desired terminal row on $j\le 0$
to be the undisturbed carrier at tick $N$. Reconstruct the preceding
row from its prescribed pair at $-1,0$, solving for $z_{j-2}(t)$ as
$j$ runs down from zero. Repeat in reverse instruction order.

[Commands.restore](../../../Rule30/Commands.lean) proves that reversing a
28-site period of any carrier phase synchronizes the backward
recurrence regardless of the incoming pair. The finite patch starts
at $1-28N$ and occupies $28N+8$ cells. Compilation uses only the pulse
sequence to build the left part. The two operands are inserted
separately. No external input or reset occurs during execution.

The same compiler also supports a one-bit accumulator. A pulse
updates $x$ to $u\oplus(v\lor x)$. The four pulse choices give all
four unary Boolean functions. `Commands.scan` proves every prefix
of a running fold for any chosen binary operation.

## A sequence of NAND gates

For inputs $a,b,c_1,\ldots,c_m$, first apply NAND to $a,b$.
The first register is now zero. Before each subsequent NAND, load
the next operand with `00222` for zero or `00012` for one. Either takes
five ticks and leaves the preceding result in the second register.
At tick $t=7+12j$, site $8-t$ contains the NAND fold through $c_j$,
with $j=0$ denoting the first two inputs alone.

One final `0` pulse connects the result to the carrier. At every
$t=8+12m+4k$, site $8-t$ contains the final bit. [Nand.lean](../../../Rule30/Nand.lean)
proves both the per-gate checkpoints and this unbounded readout.

## A gate moving the other way

For any five adjacent bits $x,a,b,c,d$, two ticks give

$$
x \oplus ([a=b]\land (c\lor d))
$$

two sites to the right of $x$. Consequently `x a 1 b 0 0 0 0`
yields the four data cells `(x XOR (a AND b)) a 1 b`, shifted right
by two sites, with arbitrary surroundings. Four more initial zeros
allow a second application restoring the inputs. A blank right tail
allows any number of repetitions. [Toffoli.lean](../../../Rule30/Toffoli.lean)
proves the identity and the gate.

## Exactly what the register can compute

[RegisterPower.lean](../../../Rule30/RegisterPower.lean) classifies the action on
the final two bits. There are 28 different maps, each realized by at most
two instructions. The 16 single instructions plus each of `0,1,2,4,5,7`
followed by `6` or `9` give distinct representatives. The set contains
the identity and is closed under prepending any instruction.

Every block action T satisfies T⁶ = T². Therefore a fixed block per
occurrence of a letter, followed by a predicate of the final pair, cannot
distinguish lengths six and two. In particular the model cannot count
modulo three under this convention. Repeating `6` does increment A + 2B
modulo four. These restrictions concern the boundary state of this
instruction set. They make no claim about the stream of intermediate
outputs, the elapsed time or other regions of the Rule 30 orbit.

## What remains

A finite register and an externally compiled instruction list do not
supply unbounded conditional execution. In the left-moving frame the
register cannot write back into the incoming command stream. A universal
construction must arrange storage and feedback elsewhere in the orbit
and justify a fixed detector at every tick. The right-moving gate is
a separate construction. No connection between the two is assumed.
