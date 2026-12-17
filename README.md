# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Structures](https://rule30.computer/#structures)** ·
**[Rule 110 simulations](https://rule30.computer/#circuits?category=simulation)** ·
**[Universality](https://rule30.computer/#proof)** ·
**[Full whitepaper](https://rule30.computer/rule30-computer.pdf)**

## Is Rule 30 universal?

**This remains an open question.** A fixed eight-rule cyclic tag system
can simulate any two-counter program. In one Rule 30 experiment an
external reader uses the width of a row to construct a proposed history
and verify the queue operations. The cells test whether the candidate
matches the input. The [formal result](Rule30/TrackPairReadSnapshotTheorem.lean#L69)
concerns eventual acceptance by that combined procedure. It does not
establish that Rule 30 carries out the universal computation itself.

[Compare the approaches](https://rule30.computer/#proof) ·
[Examine the reader](https://rule30.computer/#simulator?computer=eight&study=current-row) ·
[Limits of short signals](research/track/snapshot_cook/README.md)

## Run a program

One row of black and white cells spells **RULE 30** in 56 instructions.
The initial row holds the program and two input bits. Every tick, every
cell applies `left XOR (center OR right)`. The simulator reads one output
bit per instruction. All 316 ticks run without outside input.

**Choose a computer** from the title on the [Simulator](https://rule30.computer/#simulator).
Each has its own program editor or editable input, instruction set, playback and share link.

| Computer | What you can program | What runs on screen |
| --- | --- | --- |
| [Simple computer · 2 bits](https://rule30.computer/#simulator) | Chain [16 Boolean instructions](https://rule30.computer/#simulator?op=7&ab=11) on two bits. Pick a truth table row to run it. | Rule 30 cells, four register states |
| [Ternary computer · 2 trits](https://rule30.computer/#simulator?computer=trits) | Move, branch, copy, add and count with two registers holding 0, 1 or 2. | Rule 30 cells, nine register states |
| [Cyclic tag system · 5 rules](https://rule30.computer/#simulator?computer=bobbin) | Program a growing queue with five repeating rules. [Compare all 16 gates](https://rule30.computer/#simulator?computer=bobbin&run=loop00&k=364) on one loop with four inputs. | Full Rule 30 program, live queue, fixed alarms on restricted inputs and [returning writes](https://rule30.computer/#simulator?computer=bobbin&study=feedback) |
| [Cyclic tag system · 8 rules](https://rule30.computer/#simulator?computer=eight) | Edit four letter rules, try [unbounded growth](https://rule30.computer/#simulator?computer=eight&run=grow) or follow [Collatz steps](https://rule30.computer/#simulator?computer=eight&run=collatz). | Rule 30 execution, live commands, fixed alarms and the [width test](https://rule30.computer/#simulator?computer=eight&study=current-row) |
| [Two-counter computer](https://rule30.computer/#simulator?computer=universal) | Edit a two-counter program. Step through its [compiled cyclic tag table](research/compass/abacus/README.md) down to the [last high](https://rule30.computer/#simulator?computer=universal&example=transfer&step=7&pop=591). | Compiled Rule 30 run with an external reader and a [direct physical transfer](https://rule30.computer/#simulator?computer=universal&study=transfer) |

[Follow the eight-rule compiler, halt experiments and counter programs](guide/computations.md).

## Research directory

Browse the [research index](research/README.md) by topic. Each study has
a folder with its notes and any companion scripts. Start with the
[handoff](research/project/handoff/README.md) for current priorities or the [proof plan](research/project/proof_plan/README.md)
for the original approach. The [C++ sources](native) support the larger searches.

From the repository root, run a script by name. For example, this command
compares the Rule 30 output with the reference queue until it empties at tick 12.

```sh
python3 -m research rule30 000
```

## Reading guide

The [whitepaper](https://rule30.computer/rule30-computer.pdf) opens with
the [proof standard](https://rule30.computer/rule30-computer.pdf#page=2)
and a [chapter index](https://rule30.computer/rule30-computer.pdf#page=3).
The guides below follow the same order.

| Guide | What to explore | PDF |
| --- | --- | ---: |
| [I. Programs and finite control](guide/programs.md) | Print seven characters, evaluate formulas and run a four-state automaton. | [5](https://rule30.computer/rule30-computer.pdf#page=5) |
| [II. Signals and feedback](guide/signals.md) | Follow a bit across the row and back to the gate that wrote it. | [16](https://rule30.computer/rule30-computer.pdf#page=16) |
| [III. Memory and writes](guide/memory.md) | See a stored answer choose the next address. | [29](https://rule30.computer/rule30-computer.pdf#page=29) |
| [IV. Timing and arithmetic](guide/timing.md) | Use delays to count, test for zero and compare two lengths. | [49](https://rule30.computer/rule30-computer.pdf#page=49) |
| [V. Growing storage](guide/storage.md) | Recover old records after a reset and watch a growing word trigger a stop signal. | [75](https://rule30.computer/rule30-computer.pdf#page=75) |
| [VI. Scans and transformations](guide/scans.md) | Add numbers of any width and follow cyclic tag programs. | [113](https://rule30.computer/rule30-computer.pdf#page=113) |
| [VII. Paths to universality](guide/universality.md) | Examine the external test, compare six approaches and see the limits on halt signals. | [176](https://rule30.computer/rule30-computer.pdf#page=176) |

<a name="what-is-proved"></a>

[Browse the circuit directory](guide/circuits.md) ·
[What is proved](guide/proofs.md) ·
[Research plan](research/project/proof_plan/README.md)

## Quick start

[Open the simulator](https://rule30.computer/) or extract the
[offline lab](https://rule30.computer/rule30-lab.zip) and open the HTML
file. To run from a checkout, serve the site at [localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

[Build and verify](guide/build.md) · [Search for circuits](guide/search.md) ·
[Audit the Lean proofs](tests/Audit.lean) · [Rebuild the paper and recording](paper/README.md)
