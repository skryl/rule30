# VII. Paths to universality

[Reading guide](../README.md#reading-guide) · [Paper, p. 91](https://rule30.computer/rule30-computer.pdf#page=91) · [Interactive circuits](https://rule30.computer/#circuits)

**Turing universality is open.** The [proof plan](../PROOF_PLAN.md)
allows the same kind of repeating backgrounds as Rule 110. An encoder
must place any program and input in a finite patch between two fixed
backgrounds. From then on, Rule 30 runs alone. A fixed pattern at fixed
sites must appear if and only if the simulated program halts.

## Five routes under study

The paper describes [five possible constructions](https://rule30.computer/rule30-computer.pdf#page=92).
One working construction that meets the [full proof obligations](https://rule30.computer/rule30-computer.pdf#page=94)
would settle the question.

| Approach | What the construction still needs |
| --- | --- |
| [Cyclic tag systems](../PROOF_PLAN.md) | After reading and deleting the head, append the selected word and restore the representation of the queue. |
| [Two counters](../WATCH_UNARY.md) | Update either unbounded count and branch on zero while preserving the other count. |
| [Arithmetic search](../Rule30/Diophantine.lean) | Enumerate candidate inputs and test the equation on each one in a single run. |
| [Growing words](../WATCHED.md) | Give a compiler and an invariant showing how an existing word update simulates a universal machine. |
| [Recurrent memory](../QUAD_SHUTTLE.md) | Select, read and rewrite old records repeatedly while keeping all other data usable. |

## What can run repeatedly?

Three experiments isolate different parts of the queue problem.
The [two-record circuit](../WATCH_HEAD_CHOICE.md) reads a modified
record on the next sweep, in a fixed alternating order. The
[traveling pulse](../QUAD_GLIDER.md) preserves an arbitrary unread
suffix through one scan. The [chain of gates](../FORWARD_CHAIN.md)
lets the previous answer choose a gate on fresh operands. A single
queue machine needs all three capabilities, including a way to
consume the new symbols on later passes.

| Initial row | What Rule 30 does | Limitation |
| --- | --- | --- |
| [One changed cell on a period-20 background](../RULER.md) | Visits infinitely many counter digits, each infinitely often. A block carrying each digit controls the next one. | Carries follow a fixed schedule. |
| [Five register bits and 43 program cells](../PROGRAMMABLE.md) | Repeats any three-input gate or two linked two-input gates every 2,048 ticks. The second gate can read a value the first gate wrote in the previous round. | The two writable bits return after at most four rounds. |
| [Two input cells and an unchanging program](../CHAIN.md) | A selector controls whether three or four writes occur before a read. The result feeds the next selector forever. | One bit crosses each stage. |
| [Conditional tests](../BRANCHES.md) | A bit selects between two polynomials. A zero test writes the bit for the next instruction, indefinitely. | The same operands return each round. |
| [Countdown with four raw data sites](../CONTROL.md) | A Toffoli acts on each positive step or once at the exit. A separate chain lets a computed bit adjust a later operand. | The operand is used up or reloaded unchanged. |

## Limits on proposed constructions

**[Read the proof plan](../PROOF_PLAN.md).** Lean verifies the reduction to
whole-tape passes and a bound that rules out the current alternating left
background for fixed-window universality. The main open step is an
autonomous Rule 30 implementation of the pass. Lean rules out the proposed
two-bit lookup table at both pilot clocks.

**[General alarm restriction](../PROOF_PLAN.md#which-alarms-could-work).**
For every finite patch between periodic tails, Lean proves a linear
bound on the number of ticks needed to decide whether a stationary
`0`, `1` or `11` will ever occur. These three markers cannot report
universal halting under a computable encoding.

**[Five-cell alarm exclusion](../Rule30/Plan/Header.lean).** Lean proves that
the pilot cannot be implemented on every input by a five-cell header,
distinct fixed blocks of width 1–6 and a left period of length at most
four if the halt detector lies inside the header. The result allows
any right period, any input-dependent trailer and any pass clock.

## What remains open

For the cyclic tag route, construct an effective encoder for a
universal source and prove a relation that handles arbitrary appends,
including mixed symbols and phase changes, for unbounded time. The generic
certificate allows varying step durations and discarded information.
Its abstract function fields alone do not enforce computability or a
faithful state decoder. Those obligations must be discharged for the
specific construction. Prescribing an already computed trace would put
the computation into the encoder.

For comparison, Cook's [Rule 110 construction](https://arxiv.org/abs/0906.3248)
uses a compiler and a proof that the encoded structures compose indefinitely.

---

[Proof plan](../PROOF_PLAN.md) · [Theorem index](proofs.md) · [Back to the guide](../README.md#reading-guide)
