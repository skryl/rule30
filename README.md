# Rule 30 Programmable Computer

**[Simulator](https://rule30.computer/#simulator)** ·
**[Circuits](https://rule30.computer/#circuits)** ·
**[Structures](https://rule30.computer/#structures)** ·
**[Universality](https://rule30.computer/#proof)** ·
**[Book (PDF)](https://rule30.computer/rule30-computer.pdf)**

Can the same rule that draws a triangle from a single black cell run a
program? [Watch a two-bit register print `RULE 30`](https://rule30.computer/).
The initial row holds two input bits and 56 instructions. For 316 ticks,
each cell applies `left XOR (center OR right)`. The simulator reads one
output bit per instruction and groups the bits into seven characters.

## Run a program

Try a [Boolean instruction](https://rule30.computer/#simulator?op=7&ab=11),
[send a bit to 44 receivers](https://rule30.computer/#proof?lab=fanout)
or [step through a two-counter program](https://rule30.computer/#simulator?computer=universal&example=transfer&step=7&pop=591).
The [example guide](guide/examples.md) explains which steps the cells
perform and where the browser assists.

## Reading guide

[*Programming Rule 30*](https://rule30.computer/rule30-computer.pdf) by
Aleksey Skryl and Astra 6.3 covers 21 chapters. Use the
[contents](https://rule30.computer/rule30-computer.pdf#page=3) to jump
to a chapter or the [reading guide](guide/README.md) to find a runnable example.

| Book part | What to look for | Further reading |
| --- | --- | --- |
| [I. Machines](https://rule30.computer/rule30-computer.pdf#page=5) | From a two-bit register to queues and counters. | [Programs](guide/programs.md) |
| [II. Circuits](https://rule30.computer/rule30-computer.pdf#page=23) | How a result returns to a gate, selects an address or changes a count. | [Circuit directory](guide/circuits.md) |
| [III. Structures](https://rule30.computer/rule30-computer.pdf#page=143) | An illustrated guide to 208 patterns and their roles in running machines. | [Structure dictionary](guide/structures.md) |
| [IV. Universality approaches](https://rule30.computer/rule30-computer.pdf#page=250) | Six approaches, the cost of an external reader and limits on local alarms. | [Proof status](guide/universality.md) |

[All chapters and examples](guide/README.md) · [Book source (TeX)](https://rule30.computer/rule30-book-source.tar.gz)

<a name="what-is-proved"></a>

## What can one row compute?

Rule 30 can evaluate [any NC¹ circuit](research/general/complexity/POSITIVE.md)
in polynomial space and time. Each initial cell holds a constant or a copy
of an input bit. A [fixed 15-cell alarm](research/bobbin/logic_return/Prime.md)
can report a true result and stay silent forever on false.

Prediction on explicit rows is NC¹-hard and in P. Two compact
descriptions can install an exponentially long row. On prescribed
layouts, both a [timed read](research/general/complexity/SUCCINCT_GATE.md)
and the [first local report](research/general/complexity/SUCCINCT_FIRST.md)
are PSPACE-complete prediction problems. [Compare the input models](guide/prediction.md#compact-rows).

A [signed counter](research/bobbin/relay/TWIN_GATED_RUN.md) can grow without
bound. Its control bit chooses whether to add or subtract. Lean verifies
every legal step and the first attempted subtraction at zero.

<a name="what-can-already-run-on-one-board"></a>
<a name="can-rule-30-compute-every-boolean-function"></a>
<a name="can-we-turn-rule-30-into-rule-110-by-grouping-cells"></a>
[One-board results](guide/one-board.md) ·
[Boolean functions and block simulations](guide/prediction.md) ·
[Complexity](https://rule30.computer/#proof?route=complexity) ·
[Lean proofs](guide/proofs.md)

## Is Rule 30 universal?

**Open.** [Two independent readers](research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE.md)
can recognize when any two-counter program halts. They never change
the row. They decide *where* to read the stop bit by meeting. A
[nonhalting run](research/bobbin/relay/TWIN_GATED_BUNDLE_CHAIN_ESCORT_MATE_COPY.md)
copies any fixed neighborhood of that meeting.

The cells themselves can [write and relay three live bits](research/coupler/stripe_select/BANK_RELAY.md)
repeatedly. Can the result choose the next instruction on a growing store?

The [eight-rule queue](research/track/spool/forecast.md) has a physical
alarm for one rewrite. Repeating it still takes an external reload.

<a name="other-routes-to-universality"></a>
[Research priorities · 25 December](research/project/handoff/december25.md) ·
[Queues and halting](guide/simulation-status.md) ·
[Original research plan](research/project/proof_plan/README.md)

## Quick start

Download the [offline simulator](https://rule30.computer/rule30-lab.zip)
or run this command at the repository root and open
[localhost:3000](http://localhost:3000/).

```sh
python3 -m http.server 3000 --directory docs
```

<a name="research-directory"></a>
[Build and test](guide/build.md) · [Research catalog](research/README.md) ·
[Repository directory](guide/examples.md#research-directory) ·
[Current handoff](research/project/handoff/README.md)
