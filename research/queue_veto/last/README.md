# One command before exhaustion

For **any cyclic tag program and input**, a four-slot compiler makes
the final nonempty tape recognizable by comparing two moving Rule 30
cells with two earlier samples. At every fourth launch a single such
comparison suffices. The reference always comes first on the same
orbit. Either test allows an arbitrary common extra wait.

**The comparisons require an authenticated command.** They have
unbounded false positives at other times. The construction leaves
open how to recognize the launches physically and report at a fixed
site without an external reader.

## Compiler

Replace b by **0 b 0 1**, prepend one inert 1 and expand each table
entry into four slots. In order, the slots emit nothing, nothing,
the coded appendant, and nothing. Only the third slot reads data.
The leading 1 and the final 1 of each codeword are processed by the
first slot of a block. This convention handles an empty input with
one genuine preterminal launch.

For each source command i the [compiled state](../../../Rule30/QueueVetoLastPath.lean)
at rank 4i+1 has precisely the coded source tape and the corresponding
phase. If the source first becomes empty at i, the compiled tape at
rank 4i is just the inert 1 and becomes empty at rank 4i+1.

| Rank | Leading bits while a source command remains |
| --- | --- |
| 4i | 10 |
| 4i+1 | 0 b |
| 4i+2 | b 0 |
| 4i+3 | 01 |

There are never two adjacent ones. Every nonempty tape ends in one.
The [shape proof](../../../Rule30/QueueVetoLastShape.lean) covers all intermediate
commands, including those processing generated symbols.

## Why the short test works

The Binary body uses least-significant-first digits 1+b. The absolute
clock age at rank j is 2^j (2 body + 5). The normalized age is one
modulo eight precisely when the body is two modulo four. An empty
tape fails this test. A tape of length at least two would need an
initial 11, which the compiler excludes. The singleton 1 passes.
Its next instruction removes it without writing.

The [seed](../../../Rule30/QueueVetoLastSeed.lean) consists of the literal
compiled input immediately to the left of site 0 and the flattened
compiled appendants starting at site 0. The western exterior is the
533-cell Canal period and the eastern exterior is zero. Preparation
does not run the tag program. The move verifier has the fixed table
of appendant lengths.

Let P be this header's strobe period and let N be the absolute
clock age of an authenticated launch. For r = j+1 and j+2 compare
the following two cells, for any common delay s ≥ 0.

| Sample | Tick t | Physical site |
| --- | --- | --- |
| Reference | P 2^j + s | tap(r) + t |
| Command | P N + s | tap(r) + t |

[Both comparisons match](../../../Rule30/QueueVetoLastRead.lean) exactly on
the final nonempty tape. At j = 4i the first comparison always
matches, so [the second alone](../../../Rule30/QueueVetoLastSingle.lean)
detects exhaustion of the source at i. The tap indices depend on
rank and need not describe neighboring sites. The criterion neither
branches on the program phase nor tests a tape-length bound.

## Remaining synchronization problem

The [route proof](../../../Rule30/QueueVetoLastRoute.lean) authenticates each
launch from the preceding physical Binary move relation. That
relation still checks a moving band and determines the next wait.
It requires unbounded work from the verifier. This is distinct from
the short comparison once a launch is supplied.

The [alias proof](../../../Rule30/QueueVetoLastAlias.lean) shows why merely
scanning the two cells fails. At an authenticated launch a match
forces N = 9·2^j. At *every* rank and for *every* input, arbitrarily
late other ages of the form 2^j + 2^(j+3)k match the same two cells
but are not launches of that rank. This includes computations that
never halt. An autonomous receiver must preserve authentication or
reject those aliases in some other way.

## Reproduce

```sh
lake build Rule30.QueueVetoLastAlias
python3 -m unittest discover -s tests -p test_queue_veto_last.py
python3 -m research queue_veto_last
python3 -m research queue_veto_last --backend packed
```

The tests enumerate 735 small program/input pairs through five
source commands or earlier exhaustion. The direct replays use the
actual periodic seed without shortening delays. For rules (0, ε)
on input 1, the generated zero is consumed and the preterminal
comparison matches at tick **36,864**. The empty launch follows at
tick **40,960**. In that example the native runner and independent
packed recurrence agree at delays 0, 1 and 13.
