# The register sets the next instruction time

One eight-cell word, **00101010 at sites −6 through 1**, marks each instruction. Read adjacent sites 3 and 4 as p and q. Six ticks later site 2 gives NAND(p,q), and seven ticks later sites 1 and 2 both hold the answer. The same eight-cell word next occurs exactly **8 ticks after a high result or 16 ticks after a low result**. Site 2 is zero at every instruction.

Every instruction obeys these rules, with no bound on the number of instructions. The duration follows from the actual state. At a transfer, the result also passes through the site-2 latch three ticks after the instruction. Comparing two copies which differ only in that latch forces either duration. The ordinary run makes its own choice and continues.

## Program and two outputs

Choose any ordered pair of Boolean functions g and h of two arguments. Bit `a + 2b` of each truth table gives the result on a,b. One 15-bit program works for all four assignments. Begin the eight-tick processor at phase four, with sites 1 onward packed in low-bit-first order as

    0xd | (a << 1) | (b << 4) | (program(g,h) << 5) | (suffix << 125)

Only sites 2 and 5 carry the raw data. Sites 6 through 20 carry program bits and sites 21 through 125 are zero. Any finite payload may start at site 126. Sites −7 through 0 read `01111101`. Starting at −8 and going to the left, repeat `1011111`.

Watch the four words below continuously. The first hit gives both function values directly at sites 3 and 4. Site 6 holds their parity. The processor immediately uses the two outputs as its next NAND inputs, which determine its next instruction time.

| p = g(a,b) | q = h(a,b) | Sites −6 through 8 | Gap in ticks |
|---|---|---|---|
| 0 | 0 | 001010100001011 | 8 |
| 1 | 0 | 001010100101101 | 8 |
| 0 | 1 | 001010100011110 | 8 |
| 1 | 1 | 001010100111000 | 16 |

Equivalently these labels read `001010100 p q 1 (p XOR q) (!p) (!q)`. The first selected command occurs between ticks 5 and 117 inclusive. No count of transfers, instructions or ticks is needed to identify it. Later hits of the full labels can occur.

The four shorter words `001010100 p q 1` select instructions whenever site 5 is high. **Every nine processor passes** include such an instruction, even on an arbitrary valid processor state. This guarantee concerns the union of the shorter words. It leaves open the recurrence of individual labels and general unbounded program synthesis.

## Check the result

    python3 -m research quick_dispatch --run 6 14 0 1
    python3 -m research quick_dispatch --check --suffix 0x1234567
    python3 -m research quick_dispatch --search
    lake build Rule30.QuickDispatchLayout

The example uses XOR and OR. The first selected instruction at tick 21 has both operands high. Tick 28 stores zero, so the next instruction occurs at tick 37. The checker evolves an ordinary physical cone through tick 256 on all 1,024 assignments. The search independently enumerates all 32,768 program words. Lean checks the selected programs and proves the scheduling rules for all future time.

| Lean source | Main result |
|---|---|
| QuickPace | The input cells, NAND, next instruction gap and one-cell comparisons |
| QuickPaceRun | Every hit, variable durations, unbounded growth and predecessor recovery |
| QuickPaceStop | A simulation with a stationary stop pattern of any finite width at instructions |
| QuickIssueSearch and QuickIssue | The nine-pass recurrence bound for commands marked at site 5 |
| QuickDispatch and QuickDispatchRun | First selected command, data, parity, next register and timing |
| QuickDispatchData and QuickDispatchLayout | All function pairs, input separation and arbitrary extra payload |
