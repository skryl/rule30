# A computed bit selects the next physical read

Two bits pass through a programmable Rule 30 circuit. One bit chooses
between two physical sites for the other. The bit from that site then
determines where the next read happens. Both bits arrive in a fresh
register. A single common program works on all four input pairs.

One fixed circuit computes **NAND and XOR** indefinitely. Flip the
selected cell at either of the two visits in any round. **Every later
observed pair differs** from the pair on the original orbit. This is a
diagnostic comparison. The ordinary run needs no interventions.

```sh
python3 -m research live_feedback 00 --rounds 5
python3 -m research live_feedback 00 --rounds 5 --first 1
python3 -m research live_feedback 10 0123 0213 2330
```

Map digits give the next states for inputs 00, 01, 10 and 11, in that
order. Each digit stands for its two-bit binary expansion. For example,
2330 is the NAND and XOR circuit.

## One orbit

| Round | Tick | Pair | First site, bit | Second site, bit | Next pair |
| ---: | ---: | --- | --- | --- | --- |
| 0 | 0 | 00 | 9, 0 | −81, 0 | 10 |
| 1 | 1950 | 10 | −1165, 1 | −1251, 1 | 11 |
| 2 | 3900 | 11 | −2335, 0 | −2425, 0 | 00 |

The first and second samples occur 5 and 155 ticks into the round.
For round n set k = 1950n and j = −1170n. At tick k the cell at j+4
is c. At k+5 the two cells at j+5 and j+9 hold NAND(c,b) and b.
Select j+5 when c is one and j+9 otherwise. The selected bit is
c XOR b. XOR it with c to recover b. At k+150, the cell at j−86
holds b. This bit now selects j−85 or j−81 at k+155 to read c with
the corresponding polarity. The next pair in this circuit equals
the NAND cell and the first selected bit exactly.

Each of the two reads starts a swap. After both swaps, the original
pair is back at a fresh address. The remaining eleven instructions
implement the chosen transition. For a diagnostic copy, put either
desired value at each selected site with its indicated polarity.
All four pairs can be supplied this way. Every later letter runs on
the changed state, and the unused program survives in full.

## The commands

Every instruction takes 150 ticks and consumes 240 rays in coordinates
moving right at speed one. A fourteen-cell code carries the two bits.
The initial codes in hexadecimal are 086f, 386f, 1dbe and 32fe, with
the lowest bit on the left. The program occupies the entire left
half-line. The circuit works for any exterior to the right of the code.

At +17 a six-cell word carries the early bit c and the actual two
late writes L and R, interpreted as the pair

```text
(c, (NOT L) OR ((NOT c) AND R)).
```

The ordinary pair is (c,b). Flipping L for c=1 or R for c=0 flips b.
Nine further protected commands carry this pair through one instruction.
At +137 both destination cells are preloaded to one. At +150 the full
fourteen-cell encoding of the output pair is ready.

| Instruction | Action on 00, 01, 10, 11 |
| --- | --- |
| I | 0123 |
| L | 1023 |
| S | 0213 |
| U | 0132 |
| M | 1123 |

Breadth-first search gives all 256 maps in at most eleven instructions.
The compiler pads shorter words with I. Add the two initial swaps for
a uniform cost of 1950 ticks per map. No part of the compiler needs
the current state. The replay constructs the protected commands by
inverting each tick from right to left, eight cells at a time. It
then evolves the packed initial row, sampling the live physical sites.

## What is fixed

For any **finite list of transitions**, the left tail is the same
period-2661 field as in [Echo](../echo_archive/README.md). The right tail is
zero. The final pair is handed to the infinite terminal circuit.

For **one transition repeated forever**, each chosen transition has
its own eventually periodic left half-line, fixed for all four inputs.
The right tail is again zero. Finite programs agreeing on their first
r instructions agree on the nearest 240r program cells. These prefixes
determine the infinite field. A physical return and a finite-state
recurrence prove eventual periodicity without enumerating the period.
The Python replay uses exactly the required finite prefix of this
field for the requested rounds.

The controller carries two bits. A repeated transition on four states
has bounded memory, and the NAND and XOR example has a three-round
cycle after at most one round. The construction leaves open how to
fetch a new instruction from growing writable storage.

## Checked statements

Import `Rule30.Crossing.EchoFeedback`. The namespace ends in
`Route.Waves.Dock.Echo.Live`.

| Modules | Main statements |
| --- | --- |
| EchoCapture, EchoTrain, EchoMachine | `sent`, `Train.sound`, `completed` check capture and every transfer. |
| EchoOperation, EchoProgram | `branch`, `single`, `forced`, `fixed_tails` and `end_state` cover independent edits, the continuation and terminal behavior. |
| EchoCompiler, EchoPort | `correct`, `Ready.adaptive` and `Ready.unmodified` implement all maps and both adaptive reads. |
| EchoControl | `backgrounds`, `measured` and `diagnostic` handle finite input words and all later readouts. |
| EchoForever, EchoCircuit | `periodic`, `fixed_background`, `orbit` and `repeated` handle the indefinitely repeated transition. |
| EchoFeedback | `Feedback.sampled`, `Feedback.clock` and `Feedback.permanent` prove the physical NAND and XOR link, period and single-site response. |

```sh
lake build Rule30.Crossing.EchoFeedback
python3 -m unittest discover -s tests -p 'test_live_feedback.py'
```
