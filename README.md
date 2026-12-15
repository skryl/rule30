# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/)** ·
**[Instructions](https://rule30.computer/#instructions)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Universality](https://rule30.computer/#proof)**

One row of black and white cells spells **RULE 30** in 56 instructions.
The initial row holds the program and two input bits. Every tick, every
cell applies `left XOR (center OR right)`. The simulator reads one output
bit per instruction. All 316 ticks run without outside input.

[![Rule 30 spells seven characters one bit at a time. Watch the recording.](docs/rule30-demo.gif)](https://rule30.computer/rule30-demo.mp4)

**Is Rule 30 Turing universal?** Still open. An observer can follow
any cyclic tag program on a single run. A [halt routine](COMPASS_SIREN.md)
writes a permanent stop symbol on the simulated tape. A separate
[growing word machine](QUICK_LIBRARY_STEER_SIGNAL.md) signals a stop
at one fixed cell. The [open problem](guide/universality.md) is to
get an unmistakable signal for arbitrary programs.

**A generated first mark.** In a [two-command Queue](WATCH_HEAD_FIRST.md),
the first instruction can generate the first marked one. A fixed pair of
cells reports correctly on all seven tapes of length zero through two.
On input `1`, changing the generated cell at tick 196 prevents the report
at 15,390. On input `10`, an earlier write determines the outcome before
the final mark could reach the detector. The result covers a finite
family. A [separate reader](COMPASS_QUEUE_FAST.md) verifies the commands.

Two more stationary alarms cover inputs of unbounded length.
[Aperture](COMPASS_BELL_APERTURE.md) reports at a time determined by
the first generated mark. [Loom](FORWARD_LOOM_LATCH.md) stays silent
even on a family whose tape doubles forever. Each handles a particular
decidable program. For arbitrary programs [Crest](COMPASS_BELL_CREST.md)
still needs an external reader with unbounded memory.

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
| [VII. Paths to universality](guide/universality.md) | Compare five approaches and the proof each still needs. | [144](https://rule30.computer/rule30-computer.pdf#page=144) |

<a name="what-is-proved"></a>

[Browse the circuit directory](guide/circuits.md) ·
[What is proved](guide/proofs.md) ·
[Research plan](PROOF_PLAN.md)

## Quick start

[Open the simulator](https://rule30.computer/) or extract the
[offline lab](https://rule30.computer/rule30-lab.zip) and open the HTML
file. To run from a checkout, serve the site at [localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

[Build and verify](guide/build.md) · [Search for circuits](guide/search.md) ·
[Audit the Lean proofs](tests/Audit.lean) · [Rebuild the paper and recording](paper/README.md)
