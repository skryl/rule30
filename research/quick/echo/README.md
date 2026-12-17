# A pair of gates on a running instruction clock

Choose any two truth tables G and H, and choose which original input to keep. A single initial row computes R = G(a,b) and then H(a,R) or H(b,R). The **first two hits** of two fixed detectors provide these results. The clock continues indefinitely. No external schedule, register writes or cutoff are used in this execution.

The same program also works when one diagnostic copy changes the latch at just one site. Replacing R with v gives H(a,v) or H(b,v) at the next hit. Lean checks all 512 programs, all four assignments and both possible latch values. Extra payload can be added from site 446 onward.

## How a result sets the timing

Every occurrence of a [selected command](../dispatch/README.md) has this property. Write t for the command time and R for its NAND output.

| When | What happens |
|---|---|
| t+3 | For a command with second operand 1, site 2 is R. This is the comparison latch. |
| t+7 | Sites 1 and 2 hold R. |
| t+8 if R=1, or t+16 if R=0 | The next ordinary instruction has **both operands equal to R** at sites 3 and 4. |
| Seven ticks after this instruction | Sites 1 and 2 hold NAND(R,R), the complement of R. |
| t+24 | The next ordinary instruction begins, on either branch. |

The two instructions always take 24 ticks together. Only the middle instruction time changes. For either value written to the comparison latch the two operands, the complement and the interval change accordingly. The branches agree on the final **clock time**. Their growing right words can differ. The next ordinary instruction may itself be a selected command.

## Two detectors

Only commands with the second operand high count as hits here. Watch the following windows at sites −6 through 8 on every tick.

| Window | Report | Sites 3,4 |
|---|---|---|
| 001010100111000 | 0 | 1,1 |
| 001010100011110 | 1 | 0,1 |

The first hit is the answer from G. Three ticks later, site 2 is the latch carrying that answer. The next hit gives the answer from H. No other hit occurs before these or in between. Tick 437 is an upper bound on that second hit for this program table, including comparison runs. Later hits are allowed. This result leaves open how to extend the program to arbitrarily many dependent gates or select a final halt without a prescribed bound.

## Example

    python3 -m research quick_echo --run 0 6 2 1 1

Use XOR for G and the function a AND NOT R for H. With both inputs one and no extra payload, the program word is `0x11f831a`.

- The first hit at tick 29 reports sum zero. The latch holds zero at 32. The next ordinary NAND reads two zeros at 45. The clock marks the next instruction at 53.
- The second hit at tick 117 reports carry one.
- In a separate copy, changing just site 2 at tick 32 to one gives the next hit at 37 with result zero. That instruction consumes two copies of the changed value. The clock again marks an instruction at 53.

## Encoding and verification

Load the [phase-four controller](../study_return/README.md). From site 1 onward use the low-bit-first word

    program(side,g,h) | (a << 6) | (b << 13) | (suffix << 445)

The program has 23 usable bits in a 25-bit field. Its two reserved bits are zero. The raw data sites are 7 and 14. Side 0 keeps a and side 1 keeps b. Bit x+2y of a truth table specifies its value on x,y.

    lake build Rule30.QuickEchoPair
    python3 -m research quick_echo --check --suffix 0x7ff30b109d0150abc
    g++ -O3 -std=c++17 native/quick_echo_search.cpp -o quick_echo_search
    python3 -m research quick_echo --search ./quick_echo_search

The replay evolves the full light cone and checks the first two hits, the changes to the latch and the next two instruction times in 4,096 runs. The search examines every 23-bit program. Among programs which work on all eight assignments it minimizes the latest second result and then the program word. This is a search over the stated layout.

| Lean source | Claim |
|---|---|
| QuickColumns | Exact propagation of a finite window with thirteen free bits and arbitrary continuation |
| QuickDispatchLoop, QuickDispatchRound | The two copies become the next inputs and the intervals sum to 24 |
| QuickEchoToken | Two fixed words, physical latch and reentry with either supplied value |
| QuickEchoReplay | First and second hits, no extra earlier hits and extension by a suffix |
| QuickEchoData | Kernel checks of every program, input and latch choice |
| QuickEchoPair | The ordinary and diagnostic program theorems and their physical layout |
