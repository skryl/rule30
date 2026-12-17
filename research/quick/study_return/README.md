# Two answers at a stationary pair of cells

Choose two of the [16 Boolean instructions](../../../README.md) independently.
A 23-bit program configures both before the machine starts. For each
input pair, the **same two cells** receive NAND and then the two
programmed answers. The dates can depend on the data.

## A half adder

```sh
make orbit_fast transfer_search
python3 -m research quick_return 6 8 1 1
python3 -m research quick_return 6 8 1 1 --replace 0
```

The program is `00e4b4` in hexadecimal. Instruction 6 computes the
low bit of a sum by XOR, and instruction 8 computes carry by AND.
The inputs are both 1. Follow these four transfers on the unedited row.

| Transfer | Tick | Site 4 | Sites 1 and 2 eight ticks later |
| ---: | ---: | ---: | --- |
| 1 | 20 | 1 | Second input, 1 |
| 2 | 28 | 0 | NAND, 0 |
| 12 | 236 | 0 | Sum, 0 |
| 13 | 268 | 1 | Carry, 1 |

The nine transfers numbered 3 through 11 also execute. The program
prints all thirteen. At tick 24, site 2 holds the second input. The
comparison supplies 0 to this single site at that tick. It changes
NAND to 1, sum to 1 and carry to 0. Subsequent dates are read from
the changed orbit.

For any pair of opcodes g and h, any inputs a and b, and either bit v
at the first capture, the later values are

```text
2     NAND(a, v)
12    g(a, v)
13    h(a, v)
```

Bit a + 2v of the opcode gives its truth value. The usual run has v=b.
This is a complete set of **256 functions from a pair of bits to a
pair of bits**, with the outputs delivered in sequence. The proof
does not assert that the first output is the operand of the second.

## How the clock works

Initialize sites −7 through 0 to `01111101`. To the left, starting
at −8 and going outwards, repeat `1011111`. To the right, place the
following word at sites 1 through 48, least significant bit first.
All higher sites are zero.

```text
0x97d | (a << 1) | (b << 7) | (program[g + 16*h] << 25)
```

Only sites 2 and 8 depend on the data. Program bits occupy sites
26 through 48. This starts halfway through a pass of the
[eight-tick controller](../clock/README.md).

1. Watch sites −6 through 0 for `1010101`. This fixes the phase.
2. Count a transfer when sites 1 through 3 also read `110` and
   either site 4 or site 5 is high.
3. Take the data at site 4. It appears at site 2 after four ticks
   and at both sites 1 and 2 after eight.

The first transfer occurs at tick 12 if the inputs are 10 and at
tick 20 otherwise. Transfer 13 occurs between ticks 172 and 316
inclusive, including the comparisons. All timings follow from
the orbit. No command is supplied after initialization.

## What repeats forever

From any valid pass boundary there is another transfer within
17 passes. Define one machine step by advancing from a transfer
to the next. The step takes 8 to 136 ticks, preserves the allowed
states and is injective on the entire finite word. A terminal 1
moves right by precisely the elapsed number of ticks. These
properties hold for **any number of steps**.

For a machine which stops on an incoming zero, three fixed cells
suffice. Sites 0 through 2 read `000` seven ticks after that transfer.
They cannot give a false report between transfers. This particular
test may already fire on ordinary data in a two-output program.
The observer counts transfers to select numbers 12 and 13. The
construction leaves open how an unbounded program would select and
use results for itself.

## Verification

```sh
python3 -m research quick_return --check
python3 -m research quick_return --search
lake build Rule30.QuickPairLayout Rule30.QuickStop
```

The first check replays 1,024 ordinary rows and 1,024 single-cell
comparisons through [the physical orbit runner](../../../native/orbit_fast.cpp).
The [search](../../../native/transfer_search.cpp) evaluates all 8,388,608 programs
and returns the least successful index for each pair. It uses AVX-512
or AVX2 when available and has a scalar fallback. Six 64-bit words per
lane hold all data through the last search tick. Lean checks the
selected programs independently of the search.

| Lean source | What it proves |
| --- | --- |
| [QuickReturn](../../../Rule30/QuickReturn.lean) | The next transfer exists, has bounded duration and determines its predecessor. |
| [QuickMarker](../../../Rule30/QuickMarker.lean) | Physical detection and exact transfer counts, indexed from zero in Lean. |
| [QuickCapture](../../../Rule30/QuickCapture.lean) | The ordinary orbit and a comparison that supplies either value to one cell. |
| [QuickStop](../../../Rule30/QuickStop.lean) | The stop-on-zero simulation and its exact stationary detector. |
| [QuickSequence](../../../Rule30/QuickSequence.lean) | Correctness of the single-pass certificate checker. |
| [QuickPairData](../../../Rule30/QuickPairData.lean) | Kernel checks of all 2,048 cases. |
| [QuickPair](../../../Rule30/QuickPair.lean) | Physical statements for ordinary and comparison runs. |
| [QuickPairLayout](../../../Rule30/QuickPairLayout.lean) | Separate data and program cells, with both backgrounds fixed. |
