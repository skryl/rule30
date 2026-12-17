# Eight phases for a different rule set

A larger cyclic tag table fits the same [Queue](../../compass_queue/overview/README.md)
interpreter. **Eight here counts instruction phases.** It does
not count the control states of a Turing machine or the number of
bits that Rule 30 can store.

## Four freely chosen appendants

Choose any four finite words over A, B, C, D, including empty words.
Encode A as 1000, B as 0100, C as 0010 and D as 0001. The first
four phases append the encoded words for A, B, C and D respectively
if the bit read is high. The last four append nothing.

For example, choose A → A, B → CA, C → BD, D → DDD. The program is

    (1000, 00101000, 01000001, 000100010001, ε, ε, ε, ε)

Exactly one command in the first half of a round reads a high.
That command writes the selected word. The second half consumes
one more letter if available. The order matters for a singleton.
A lone D first writes DDD, then the second half removes one D,
leaving DD. A lone A empties in one round. A lone letter with
an empty appendant exhausts at command four.

[Code](../../../Rule30/TagEightCode.lean) proves the whole queue agrees
at every completed eight-command boundary, for **all four-letter
tables**. It also proves equivalence of eventual exhaustion,
including when a run stops partway through a round. A two-tag
source which halts immediately on a singleton uses a different
convention. Such a source needs a separate translation.

## A program with unboundedly many passes

Start with n copies of A followed by BD or CA. Here is AABD.

| Commands | Letter tape | What just happened |
| ---: | --- | --- |
| 0 | AABD | Initial tape |
| 8 | BDA | AA yields A |
| 16 | ACA | BD yields CA |
| 24 | AA | AC yields A |
| 32 | A | AA yields A |
| 40 | empty | A consumes its own child |

For AAAABD the final tape instead becomes a growing string of D's.
At command 80 there are six D's. Each round then adds one more.

* [Halving](../../../Rule30/TagEightHalving.lean) proves that 2m leading A's
  become m leading A's and the suffix switches between BD and CA.
  This takes m + 1 rounds.
* With 2m + 1 leading A's, the final A consumes the first suffix
  letter. This exposes either a D, which sustains the queue, or
  an A followed only by A's, which must disappear.
  [Growth](../../../Rule30/TagEightGrowth.lean) proves both outcomes.
* [Parity](../../../Rule30/TagEightParity.lean) proves that for n positive,
  AⁿBD halts exactly when the number of successive divisions of n
  by two before reaching an odd integer is odd. AⁿCA gives the
  opposite result. At n = 0 both suffixes cycle forever.

Concatenate 4ⁱ copies of A with 4ʲ copies of A followed by BD.
If i = j the combined length has exactly 2i + 1 factors of two.
Otherwise the smaller exponent gives an even count. Thus the
program halts exactly when i = j. Any two different prefixes can
be distinguished by one suffix. A finite-state recognizer of these
initial strings would need infinitely many distinct states.

## What runs in Rule 30

[Machine](../../../Rule30/TagEightMachine.lean) installs the eight-command
example on a single Rule 30 trajectory and proves the same
equivalences for the [external reader](../../forward_loom_bobbin/machine/README.md).
This result concerns the complexity of the language being read.
It cannot by itself establish a stationary alarm or universal
computation. `receiver` proves that the same Flare signalling
condition suffices for any of the four-letter tables. Constructing
that signal remains open.

## Reproduce the command traces

```sh
python -m research tag_eight 2
python -m research tag_eight 4 --rounds 10
python -m research tag_eight 4 --swap
python -m unittest discover -s tests -p test_tag_eight.py
lake build Rule30.TagEightMachine
```

The [replay](tag_eight.py) advances a literal cyclic tag queue and
an independent letter queue and checks every round. The printed
prediction comes from the proved formula and supplies no data
to either trajectory.
