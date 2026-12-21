# A one-way reader that grows two registers and uses their total

Give the five-appendant source an arbitrary finite binary word and a
separate bank. Every five sweeps it removes one bit from the input
stack and performs one addition on the **current** bank. At the end
a fixed final program runs with the bank's total as its initial
phase modulo five. In particular the program can make any of the
32 Boolean functions of this residue decide source exhaustion.

There is no execution bound separate from the input word. The reader
can visit arbitrarily many new bits, improving on the two visited
cells in the [live return](CyclerTwinWave.md). It is a one-way reader.
It spends an input field per bit, with no operation to create a new
field or revisit an old one. A reusable universal controller for the
five rules and its physical execution on Rule 30 remain open.

## A live bank

A bank is any word of high positions 1 and 2. Write x and y for
their counts. A phase history gives the write cursor at the entrance
of the bank in successive sweeps.

| Input bit | Phases | Image of 1 | Image of 2 | New pair |
|---|---|---|---|---|
| 0 | 00444 | 1 | 12 | (x+y, y) |
| 1 | 04440 | 21 | 2 | (x, x+y) |

Each label restores the history it sees. The stack provides the rest
of the row and turns that history into its one-place rotation. This
closes each five-sweep step on the ordinary queue at write phase 0.
No supplied signal acts on the queue after installation.

Start with the two labels `12`, giving counts (1,1). The latest bit
is 0 exactly when the first count is larger, and 1 when the second
is larger. Subtract the smaller from the larger to recover the
previous pair. Thus the counts retain the entire word injectively.
The bank has at least 2^n highs after the input (01)^n.

[Stream](../../../Rule30/BobbinLogicReturnCyclerTwinStream.lean)
checks the substitutions. [StreamCount](../../../Rule30/BobbinLogicReturnCyclerTwinStreamCount.lean)
proves the count recurrence and injectivity. [StreamScale](../../../Rule30/BobbinLogicReturnCyclerTwinStreamScale.lean)
proves the growth lower bound for an explicitly installed binary
input. The mathematical inverse explains what the counts store.
Implementing that inverse on the queue is a further problem.

## Two stack representations

The exact recursive representation of b followed by w has the form

~~~text
front(b)  image(stack(w))  rear(b)
~~~

The same substitution applies to every tail. It sends 0 to `222212`,
1 to `1`, 2 to `0`, 3 to `221222` and 4 to `222122`. The outer fields
erase and turn the phases seen inside into `00010`. At these phases
each image produces the original label and restores the phases.
Five sweeps therefore recover the exact stack of w.
[StreamRun](../../../Rule30/BobbinLogicReturnCyclerTwinStreamRun.lean)
checks every prefix and, with an empty end word, the bank's perpetual
return every two sweeps after the last bit. The recursive input can
grow exponentially.

The second representation gives an **explicit polynomial input**.
Use new outer fields with inner phases `44444`. At depth j each
field waits for 5j sweeps using [Drift.deposit](../../../Rule30/ForwardLoomBobbinDriftDeposit.lean).
Put first fields in reading order, the delayed end word, then last
fields in reverse reading order. For a fixed width, each binary field
has the same length on either bit. Only that bit selects its contents.
The input specification is independent of the values that the bank
will generate.

[StreamQueue](../../../Rule30/BobbinLogicReturnCyclerTwinStreamQueue.lean)
describes residual stacks by what they do on the next bit.
[StreamDelay](../../../Rule30/BobbinLogicReturnCyclerTwinStreamDelay.lean)
proves this invariant for every delayed stack.
[StreamPins](../../../Rule30/BobbinLogicReturnCyclerTwinStreamPins.lean)
gives the literal binary fields and every prefix checkpoint.
[StreamSize](../../../Rule30/BobbinLogicReturnCyclerTwinStreamSize.lean)
bounds the full input for r bank labels, k bits and an end word
of length m by

~~~text
5r + (20k+5) (30(5k+1)^3 + 30(m+23)).
~~~

The sweep count does not bound the number of bit commands
polynomially. The generated bank alone can have exponential size.

## The computed total selects further execution

Use the following history after reading the last bit.

~~~text
042444444324441344104444444444444144441344444144444332444444330
~~~

It takes each of 1 and 2 to one 3 and preserves all 63 phases.
It was found by searching simultaneous images of these two labels,
requiring a zero displacement for each at every sweep. A single
end word supplies this history and writes any fixed program D.
At the next sweep the threes disappear while advancing the cursor
by their number. This makes the subsequent trajectory agree with
running D from the phase (x+y) modulo five, starting after its first
sweep. [StreamRelease](../../../Rule30/BobbinLogicReturnCyclerTwinStreamRelease.lean)
proves agreement for every later sweep and equivalence of exhaustion.

[StreamAnswer](../../../Rule30/BobbinLogicReturnCyclerTwinStreamAnswer.lean)
uses 32 small choices of D, each with at most five labels. For each
of the five phases, within eight sweeps it has either lost every high
or entered a nonempty region that is closed under the five rules.
[Stream.deadline](../../../Rule30/BobbinLogicReturnCyclerTwinStreamScale.lean)
gives a common observation at sweep 5k+72. The queue is empty then
exactly when the chosen predicate holds. Otherwise it never empties.
The decision takes place on the original binary source. The common
observation uses a sweep boundary.

## Reproduction

~~~sh
lake build Rule30.BobbinLogicReturnCyclerTwinStreamScale
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream 0011
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream 0101
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_stream
~~~

Both [binary replays](bobbin_logic_return_cycler_twin_stream.py)
start with 806,590 bits and the same two-high bank. They run the
appendants on a shared representation of literal binary substrings.
The default program drains exactly on total residue zero.

| Input | Generated counts | Residue | Commands through sweep 92 | Exhausts |
|---|---|---|---|---|
| 0011 | (3,7) | 0 | 41,171,608 | Yes |
| 0101 | (5,8) | 3 | 41,180,339 | No |
