# Run a program

[Project overview](../README.md) · [Reading guide](README.md) · [Research priorities](../research/project/handoff/december25.md)

Choose a computer from the selector at the top of the simulator. Each
example has playback controls and a shareable link.

| Computer | Try this | Where the work happens |
| --- | --- | --- |
| [Simple computer · 2 bits](https://rule30.computer/#simulator) | Chain [16 Boolean instructions](https://rule30.computer/#simulator?op=7&ab=11) on two bits. | Rule 30 updates a register with four possible states. |
| [Ternary computer · 2 trits](https://rule30.computer/#simulator?computer=trits) | Move, branch, copy, add and count. | Rule 30 updates two registers holding 0, 1 or 2. |
| [Cyclic tag system · 5 rules](https://rule30.computer/#simulator?computer=bobbin) | Compare [16 gates](https://rule30.computer/#simulator?computer=bobbin&run=loop00&k=364) or follow [a generated bit](https://rule30.computer/#simulator?computer=bobbin&study=feedback). | Prepared families have fixed physical alarms. General queue playback uses an external reader. |
| [Cyclic tag system · 8 rules](https://rule30.computer/#simulator?computer=eight) | Try [queue growth](https://rule30.computer/#simulator?computer=eight&run=grow) or [Collatz steps](https://rule30.computer/#simulator?computer=eight&run=collatz). | In assisted playback, the cells carry readable patterns. The browser maintains the queue of addresses and selects the next command. |
| [Two-counter computer](https://rule30.computer/#simulator?computer=universal) | Step through a [compiled program](https://rule30.computer/#simulator?computer=universal&example=transfer&step=7&pop=591) or inspect a [direct transfer](https://rule30.computer/#simulator?computer=universal&study=transfer). | Compiled runs use the assisted queue. A separate physical experiment returns one bit reliably and transfers a finite set of digits. |

[Follow the compiler and the halt experiments](computations.md) ·
[Explore Rule 110 simulations](https://rule30.computer/#circuits?category=simulation)

## Research directory

| Directory | Start here |
| --- | --- |
| [research](../research/README.md) | Browse studies by topic, with scripts next to their notes. Read the [handoff](../research/project/handoff/README.md) for current limitations. |
| [Rule30](../Rule30/README.md) | Find the Lean statement behind a claim. |
| [guide](README.md) | Follow a worked example or [build locally](build.md). |
| [paper](../paper/README.md) | Edit and reproduce the book and its diagrams. |
| [docs](../docs/) | Run the [interactive site](https://rule30.computer/) served by GitHub Pages. |
| [native](../native/README.md) | Build the C++ search programs and trajectory samplers. |
| [scripts](../scripts/README.md) | Rebuild shared datasets, proof certificates and the offline site. |
| [results](../results/README.md) | Inspect the saved measurements and how to reproduce them. |
| [tests](../tests/README.md) | Run Python, C++, Lean and browser checks. |
| [wip](../wip/README.md) | Consult earlier experiments and dated checkpoints for historical context. |

## Quick start

For offline use, extract the [offline lab](https://rule30.computer/rule30-lab.zip)
and open the HTML file. To serve a checkout, run the following command at
the repository root and open [localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

With Python 3.10 or later, compare a small physical trace with its reference
queue. This example empties at tick 12. The second command locates the study, its source code and its tests.

```sh
python3 -m research rule30 000
python3 -m research.catalog --find rule30
```

[Search for circuits](search.md) · [Audit the Lean proofs](../tests/Audit.lean) ·
[Rebuild the book](../paper/README.md)
