# A comparison chooses a stream of reversible gates

On one ordinary Rule 30 row, a running bit passes through a list of
comparisons. Each write is the actual input to the next comparison.
The last flag selects one of two arbitrary, equally long streams of
four-bit instructions. Every selected instruction appears as four
consecutive physical cells and executes in two ticks. A return of the
[Spool controller](../spool/README.md) restores the comparison and
instruction storage, ready to use again with the updated selector.

Both lengths are arbitrary and finite. All returns occur on the
original orbit. The gate outputs are available in the row, but the
return restores the prepared operands. Carrying an arbitrary changed
record from one scan to the next remains open.

## What a visit does

In right-moving coordinates, ray j reads site j+t at tick t. A visit
starts at a program marker with A at −1 and B at −2. B is the first
comparison flag. Between visits the two data bits change
according to the command bit w of the outer program.

    A′ = A
    B′ = B XOR (A AND w)

For the comparisons themselves, let m be their number. At local tick
2i the five cells starting at physical site −6−2i relative to the
launch display the following bits in increasing site order.

    D  P  Q  0  F

F is the incoming flag. At the next tick the first three right-moving
rays contain D XOR (P OR Q), P XOR Q and Q XOR F. One more tick
writes

    F′ = D XOR (F AND (P = Q))

to the first ray. This is exactly where the next comparison expects F.
The same cell supplies the branch after the final comparison.

With D always low the flag ends high exactly when the initial B was
high and the two m-bit operand streams agree. Any mismatch can switch
the **whole** following program. The comparison operands are literal
at their contacts. The initial patch encodes them through a triangular
inverse, so changing one operand can require changing several initial
cells. A and B are independent single-cell inputs.

## The selected programs

Choose two independent lists of instructions of the same length.
Starting at tick 2m+47 and then every 44 ticks, let t denote the
local time from launch. The eight cells starting at physical site
12−t read

    D  P  Q  G  0  0  0  0.

The first four bits can be any chosen instruction, independently at
each position and in each list. Let D be the target, P and Q the
comparison operands and G the gate enable. Read the same four rays
two ticks later. The output is

    D′ = D XOR (G AND (P = Q))
    P′ = P
    Q′ = Q
    G′ = G.

With Q set to one this is a Toffoli gate on D, P and G. With D set to
one as well, the target computes NAND. Each instruction has its own
four rays. A scan therefore issues many selected operations without
feeding a gate output into the following gate. The comparison flags
at the earlier stage do feed one another.

The [local gate proof](../../../Rule30/TransitFetchGate.lean) applies to
every assignment at the moment of issue. Also, the
[branch law](../../../Rule30/TransitFetchBranch.lean) depends only on the flag
and the prepared cells to its west. Replacing the whole eastern
continuation is harmless. Replacing the flag with its complement
interchanges the two lists. This last statement is a separate
diagnostic.

## Encoding the stream

For every j starting at zero set the value of ray −3−j at tick
floor(j/2). The setting depends only on ray −3−j and the rays
between it and −3. Toggling the initial value of that ray always
toggles this reading. Setting the rays from right to left therefore
gives an [effective encoder](../../../Rule30/TransitFetchEncode.lean) for
an arbitrary binary sequence of these readings.

The comparison scan consumes four settings per step, in the order
0, Q, P XOR Q, D XOR (P OR Q). The remaining settings supply a
left-moving carrier. Its first bit is the branch flag XOR a prescribed
sequence and its next bit settles to one. Thus the two branch values
feed complementary binary streams into the same Rule 30 receiver.

Each instruction pair uses one 44-bit word. It makes the eight
required output cells in both branches, regardless of the receiver's
earlier contents. [Two bit masks](../../../Rule30/TransitFetchKnown.lean)
track the forced ones and zeros. Both start empty, and each tick adds
the known carrier inputs and evolves all forced values by Rule 30.
The [table proof](../../../Rule30/TransitFetchTable.lean) checks all 256 words
for both branches by kernel reduction. The proof for arbitrary
length then applies this finite result afresh at each block.

For m comparisons and s instructions per branch, the scratch strip
uses 4m+88s+10 cells. The [main theorem](../../../Rule30/TransitFetch.lean)
`Rule30.Transit.Fetch.program` proves that every issued gate completes
strictly before the next visit. Each visit reads its own B, and all
scratch cells have returned at the next boundary. A full pass over
the outer program occurs at every multiple of a common period. The
general Spool controller is finite but extremely large. No bound on
the operands or program lengths is built into Rule 30.

## A compact repeated comparison

A shorter [explicit row](../../../Rule30/TransitFetchCompact.lean) exercises the
comparison and its reuse. Set rays −6 through −1 to D P Q 0 B A, put
ones at 0 and 30, and leave every other cell blank. At ticks 0 and
16 the same three operand rays have D, P and Q. The incoming flag is
B on the first visit and B XOR A on the second. Both writes occur on
ray −6 two ticks after the corresponding visit. For example, with
D=0, P=Q=A=1 and B=0, the answer changes from zero to one.

The certificate verifies the 16-tick operation for all 32 inputs
and the return of the program after 4,096 ticks. Six possible period
doublings prove the two calls recur every 262,144 ticks. The compact
row demonstrates the scan alone. The full instruction streams use
the longer encoder.

## Independent checks

```sh
make orbit_fast
python3 -m research transit_fetch --all --backend avx512
python3 -m unittest discover -s tests -p test_transit_fetch.py
```

The [replay](transit_fetch.py) builds the western memory by inverting
whole timelines with prefix XOR. One scan compares 257 pairs and
issues 256 instructions, covering every pair of alternatives. Two
ordinary runs differ in the initial flag alone. Two separate
diagnostic runs flip the written branch flag. The native checks read
all inputs, intermediate values and gate outputs. These runs cover
one full job independently of the large outer controller.

The compact replay checks all 32 literal inputs and follows the
example through tick 65,554, observing additional returns at ticks
32,768 and 65,536. Those shorter spacings are finite observations.
The Lean recurrence uses the longer common period.
