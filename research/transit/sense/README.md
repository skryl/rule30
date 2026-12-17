# A programmable receiver for a live register

A single raw output can sense every low address of an arbitrarily wide
[carry register](../front/README.md). One fixed program handles all the
words. The receiver runs to the left of the data and takes one full
source return. Every source cell is intact at the read. A longer common
period restores the receiver, and the same answer recurs indefinitely.

For each chosen pair of low bits there are fixed values of the other
bits that make this receiver a two-input AND up to input and output
polarity. Its truth table on all the low bits has odd weight. The
[proof](../../../Rule30/TransitSenseGate.lean) gives a compiler. Odd weight gives
sensitivity and nonlinear logic, without specifying the whole table.

## Encoding and readout

Start with any finite nonempty source on blank tails. In the frame moving
right at one cell per tick, call the rightmost change after 2ⁱ ticks
ray rᵢ. Its raw value complements under a delay of 2ⁱ ticks. Every cell
strictly to its right is unchanged by that delay.

Choose m input bits and a boundary level n ≥ m. Encode a word by the
unique phase below T = 2ⁿ⁺¹ with the given bits on r₀ through rₘ₋₁ and
fixed values on rₘ through rₙ. Retain the source from a = rₙ to the
right. The unmarked cells between the input rays belong to this
phase encoding and can vary with the word. The input encoder has no
dependence on the program.

Install d = 2ⁿ + 2ᵐ − 1 program bits at a−1, a−3, …, a−2d+1. The
remaining sites to the left of a start blank, including the output
at a−2d. At tick T read the literal cell at ordinary coordinate
a−2d+T. At every multiple of T, all cells at moving coordinates
j ≥ a are restored. At multiples of P = T·2^(2d), this holds for
j ≥ a−2d. The output thus repeats at T+P·k for every k ≥ 0.
[The replay proof](../../../Rule30/TransitSenseRepeat.lean) permits arbitrary
initial cells still farther left by one-sided causality. The bound
P need not be the shortest period.

For a single-cell source with n = 4, m = 3 and the upper two bits
clear, the program in order starting nearest the source is
`00010111101111110100100`. At tick 32 the outputs in numeric order
are `01110101`, with bit zero on r₀. Hold bit one high. The gate
then computes bit zero OR the complement of bit two.

## How the compiler works

Let H be the stream at the source boundary and Δ the forward XOR
difference. For any j from 1 through 2ⁿ, put d = T−j. XOR the output
tables for all settings of the d program cells, starting the output
high. The result is exactly ΔʲH as a function of launch phase.
[Temporal integration](../../../Rule30/TransitSenseMoment.lean) and
[finite physical patches](../../../Rule30/TransitSenseCone.lean) give this
identity. Since Δ^(2ⁿ)H is constant one, the resulting tables
[span](../../../Rule30/TransitSenseSpan.lean) every predicate of phase modulo
2ⁿ. Arbitrary predicates here can require an external XOR of results
from different programs.

To obtain one physical program, choose a Boolean linear test that
detects one of the differences. For example, given two phases
different modulo 2ⁿ, the test can be XOR of the two answers. Then a
single fixed program gives opposite raw outputs on the pair. The
initial output bit can be used to choose the orientation.

For the gate compiler take j = 2ⁿ−2ᵐ+1. Its test is parity over the
2ᵐ legal input words. The difference of order j−1 changes polarity
under a delay of 2ᵐ, so its next difference passes the parity test.
Try extending the source two cells left by a zero program bit and a
blank cell. Use the difference of order j+1 at the new boundary.
[The two possible extensions](../../../Rule30/TransitSenseSplit.lean) XOR to
the current difference, so exactly one passes the test. Keep it,
advance the order and repeat. After d choices, order T compares the
initial blank output with that same cell at tick T. This
[greedy algorithm](../../../Rule30/TransitSenseCompile.lean) avoids enumerating
all 2ᵈ programs. Testing takes place during compilation. Execution
requires only the initial row.

With m = n the readout cone reaches just two sites to the right of
the boundary, so a gate may use information already encoded near the
boundary. Choosing n > m gives longer reach. Neither claim implies
independent writable memory with a general feedback path. The
proven return preserves the source, and the receiver has no way to
send the answer back to it in this moving frame.

## Reproduce

    python3 -m research transit_sense
    python3 -m unittest discover -s tests -p test_transit_sense.py

[Python](transit_sense.py) computes the program by integrating the
time columns as packed bits. Native replay uses ordinary Rule 30
evolution in disjoint cones. [The tests](../../../tests/python/transit/test_transit_sense.py)
also exhaust small moment identities and phase pairs, check signed
AND contexts and replay a full small reset cycle.
