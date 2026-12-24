# Rule 30 reading guide

Use these notes to follow a particular experiment or look up how a circuit
works. For a guided tour, read [*Programming Rule 30*](../docs/rule30-computer.pdf)
or browse the [book source](../paper/book/). The [research catalog](../research/README.md)
lists individual studies, scripts and tests. The [build guide](build.md)
explains how to run them locally.

## Machines

[Run a program](examples.md) for five interactive examples and a guide to the repository.

Start with [Programs and finite control](programs.md). Follow the 56
instructions that spell `RULE 30` and see how the browser assembles seven
characters from a register that holds just two bits.

For machines with growing queues, see [Programs and halt experiments](computations.md).
Compare the five-rule and eight-rule programs, then trace how two counters
become a sequence of queue operations.

## Circuits

[Results on one board](one-board.md) groups working circuits by the operation they perform.

The [circuit directory](circuits.md) links to runnable examples. Pick a
question to follow one operation in detail.

- [Signals and feedback](signals.md) — How does a bit reach a gate and return?
- [Memory and writes](memory.md) — How can a stored bit choose the next address?
- [Timing and arithmetic](timing.md) — How can a delay tell the next instruction that a count is zero?
- [Growing storage](storage.md) — When can a scan free and reuse a slot?
- [Scans and transformations](scans.md) — How can a scan use its last answer as the next input?

## Structures

The [structure dictionary](structures.md) pairs each name with cells to
watch and a tick to inspect. Try [moving a signal](structures.md#move-signals).
In the Canal example, a station stays at one site while a relay recreates
the packet at the next station.

To see how researchers check candidate patterns for false alarms, follow
the [circuit searches](search.md).

## Universality approaches

[Queues and halting](simulation-status.md) separates the work of the automaton from that of a reader. [Prediction and block codes](prediction.md) covers finite computation and restrictions on simulating another rule.

[Paths to universality](universality.md) compares six approaches. The
halting proof uses an external reader. The width of the current row
selects a possible history of the queue. The reader checks that history
and tests a block of cells near the right edge. Whether a fixed local
signal can announce halting for arbitrary programs remains open.

Use the [Lean proof index](proofs.md) to check which inputs, backgrounds
and observations each theorem covers.
