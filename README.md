# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Structures](https://rule30.computer/#structures)** ·
**[Rule 110 simulations](https://rule30.computer/#circuits?category=simulation)** ·
**[Universality](https://rule30.computer/#proof)** ·
**[Short proof](https://rule30.computer/rule30-proof.pdf)** ·
**[Full whitepaper](https://rule30.computer/rule30-computer.pdf)**

## Universality in Rule 30

**[Aleksey Skryl](https://github.com/skryl) + Astra 6.3** · 17 December 2026 ·
[Preprint](https://rule30.computer/rule30-proof.pdf) · [LaTeX source](paper/proof.tex) ·
[Lean theorem](Rule30/TrackPairReadSnapshotTheorem.lean#L69)

We prove universality for a precise halting test. Encode any two-counter machine
and input in one finite patch on a blank background. Let Rule 30 run without
intervention. A fixed external test of the newest row accepts arbitrarily late
if the machine halts and never accepts otherwise. **Eventual acceptance is
Σ₁⁰-complete** under computable many-one reductions.

The width W between the outermost 1s determines a possible deletion history
for a fixed eight-rule cyclic tag system. The reader checks the proposed
appendants and selects a test. A block of at most ⌊log₂ log₂ W⌋ adjacent
cells at a fixed offset from the right edge must be all zero. This checks the
candidate against the actual input. Finding the ends and computing the
schedule are additional external work. No timestamp or earlier row is needed.

[Try the test](https://rule30.computer/#simulator?computer=eight&study=current-row) ·
[Why Cook’s halt test fails on these encodings](https://rule30.computer/rule30-proof.pdf#page=6) ·
[Full computation and the two readings](Rule30/TrackPairReadSnapshotOrbit.lean)

A fixed local signal for arbitrary programs is still open. The original
encoding repeats every finite collision on every other input. Adding a distant
1 enables the width test. [All 14-bit spatial words and all 15-tick traces](research/track/snapshot_cook/README.md)
occur on these seeds, even on divergent inputs. These obstructions are specific to
the constructions in the proof.

Run `lake build Rule30.TrackPairReadSnapshotTheorem Rule30.TrackPairReadSnapshotOrbit Rule30.TrackSnapshotCookAllCM Rule30.TrackSnapshotLimitTable`
to check the main reduction and its comparisons. Run `make short-proof` to
build the preprint.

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
| [VII. Paths to universality](guide/universality.md) | Read the universality proof, compare six approaches and see the limits on halt signals. | [176](https://rule30.computer/rule30-computer.pdf#page=176) |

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
