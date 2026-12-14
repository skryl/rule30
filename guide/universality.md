# VII. Paths to universality

[Reading guide](../README.md#reading-guide) · [Paper, p. 123](https://rule30.computer/rule30-computer.pdf#page=123) · [Interactive circuits](https://rule30.computer/#circuits)

**Turing universality is open.** The [proof plan](../PROOF_PLAN.md)
allows the same kind of repeating backgrounds as Rule 110. An encoder
must place any program and input in a finite patch between two fixed
backgrounds. From then on, Rule 30 runs alone. A fixed pattern at fixed
sites must appear if and only if the simulated program halts.

## Five routes under study

The paper describes [five possible constructions](https://rule30.computer/rule30-computer.pdf#page=124).
One working construction that meets the [full proof obligations](https://rule30.computer/rule30-computer.pdf#page=126)
would settle the question.

| Approach | What the construction still needs |
| --- | --- |
| [Cyclic tag systems](../PROOF_PLAN.md) | After reading and deleting the head, append the selected word and restore the representation of the queue. |
| [Two counters](../WATCH_HEAD_EQUITY.md) | Regenerate arbitrary differences after a tie. Support decrement, increment and a zero branch on either amount. |
| [Arithmetic search](../Rule30/Diophantine.lean) | Enumerate candidate inputs and test the equation on each one in a single run. |
| [Growing words](../MOTOR_TRIPLE.md) | Preserve a readable representation of the operands through arbitrarily many resets and detect the source halt. |
| [Recurrent memory](../QUAD_SHUTTLE.md) | Select, read and rewrite old records repeatedly while keeping all other data usable. |

## What can run repeatedly?

A [14-tick gate](../PORT_WRITE.md) combines its own answer with
two physical operands. The input can affect the answer from hundreds
of cells away. The record grows by 16 cells per visit and contains
enough information to recover the history. To turn this into a memory,
let a controller select an old record, modify it and retrieve it
again while leaving the remaining records usable.

Several circuits now make decisions about growing numbers.

- [Choose an amount and test again](../WATCH_HEAD_EQUITY.md).
  A larger U increases V by one. Equality increases U by one or two.
  The changed pair supplies the next comparison. From the first
  equality onward the gap is at most two.

- [Choose which amount to change](../WATCH_HEAD_CASCADE.md). The
  result of one comparison changes U or V. A second comparison tests
  both new amounts. Each repeat starts with the original U and V.
- [Keep each change](../WATCH_HEAD_RENEW.md). Both balances survive an
  increment every eight ticks. A comparison of the updated pair directs
  a separate write. The addresses alternate and the same difference
  returns when the comparison repeats.
- [Add or subtract](../QUAD_TALLY.md). Each unit shifts the next arrival
  by 46 ticks. On nonnegative values the zero test decides which of two
  cells to toggle. The instruction sequence still comes from the seed.

Earlier benchmarks isolate individual operations.

- [Both updated registers return](../COMPASS_BORROW.md) every 64 ticks.
  Together they encode a single countdown.
- [Two balances](../WATCH_HEAD_SPLIT.md) exchange units until one
  empties, then reverse. The lap counter grows. The sum stays fixed.
- A [word-wide test](../COMPASS_PULSE.md) enables an unbounded count
  or preserves the initial number. Every test receives the same word.

In a [Gray-code register](../COMPASS_GRAY.md) a newly written digit
decides whether to stop or continue scanning the other word. All
other logical digits survive the write. The same orbit reaches
arbitrarily distant addresses. Both words together follow a single
count. Can a program choose the next operation on that storage?

A [two-record circuit](../WATCH_HEAD_ROUTE.md) computes which record
to change. The next sweep uses the change and restores both records.
In a [second circuit](../WATCH_HEAD_PIPE.md) the newly written value
chooses a destination on the next sweep. On a [growing tape](../FORWARD_STORAGE.md)
one write determines the next address, but all old writes recur
unchanged. A [growing bank](../FORWARD_WALL.md) rewrites earlier records
and uses them within each controller. A [traveling pulse](../QUAD_TRANSFER.md) can take a
different command from each record and preserve the rest of the tape.
Can a later pass use the updated records as its own commands?

| Initial row | What Rule 30 does | Limitation |
| --- | --- | --- |
| [One changed cell on a period-20 background](../RULER.md) | Visits infinitely many counter digits, each infinitely often. A block carrying each digit controls the next one. | Carries follow a fixed schedule. |
| [Five register bits and 43 program cells](../PROGRAMMABLE.md) | Repeats any three-input gate or two linked two-input gates every 2,048 ticks. The second gate can read a value the first gate wrote in the previous round. | The two writable bits return after at most four rounds. |
| [Two input cells and an unchanging program](../CHAIN.md) | A selector controls whether three or four writes occur before a read. The result feeds the next selector forever. | One bit crosses each stage. |
| [Conditional tests](../BRANCHES.md) | A bit selects between two polynomials. A zero test writes the bit for the next instruction, indefinitely. | The same operands return each round. |
| [Countdown with four raw data sites](../CONTROL.md) | A Toffoli acts on each positive step or once at the exit. A separate chain lets a computed bit adjust a later operand. | The operand is used up or reloaded unchanged. |

## Limits on proposed constructions

The [two-word scan](../COMPASS_SWEEP.md) reaches arbitrary depths.
Under a [ternary interpretation](../COMPASS_TRIT.md), it transfers
a digit and uses it to choose a branch. On a single board, any two
initial ranks eventually have a common future. For each fixed
computable predicate of the moving row, eventual acceptance in
this family is decidable. This conclusion uses a constant that
depends on the predicate. It leaves other boards, other updates
and tests at fixed absolute sites open.

**[Watched deadline](../WATCH_DEADLINE.md).** With the specified
period-seven left half, the first `01` at sites 0 and 1 is before
4 × 123⁸⁷ ticks or never occurs. This holds even for an arbitrary
infinite right half. The growing hexadecimal word therefore has
a decidable stop test.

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
