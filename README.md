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

**Is Rule 30 Turing universal?** The question is open. Watch a
[comparison choose which number grows](https://rule30.computer/#circuits?demo=growth&mode=equity&t=3912)
or [change one distant bit](https://rule30.computer/#circuits?demo=growth&mode=threegate&t=1330)
and see the answer change 95 gates later. The [next challenge](guide/universality.md)
is to let a program choose which old records to read and rewrite.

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
| [V. Growing storage](guide/storage.md) | Recover old records after a reset and watch a growing word trigger a stop signal. | [74](https://rule30.computer/rule30-computer.pdf#page=74) |
| [VI. Scans and transformations](guide/scans.md) | Add numbers of any width and explore which gates one program can supply. | [108](https://rule30.computer/rule30-computer.pdf#page=108) |
| [VII. Paths to universality](guide/universality.md) | Compare five approaches and the proof each still needs. | [123](https://rule30.computer/rule30-computer.pdf#page=123) |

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
