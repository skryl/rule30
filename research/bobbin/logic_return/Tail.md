# A cyclic tag queue in two base-five stacks

The [unframed version](Direct.md) handles data and an empty stack in
one call and reduces the number of controller pairs per phase to three.

A fixed **finite controller check** would suffice for unbounded cyclic
tag execution on Bobbin's [five binary rules](../../forward_loom_bobbin/fifo/README.md).
[The implication is proved](../../../Rule30/BobbinLogicTailResult.lean).
Whether a table of words passes the check remains open. The actual
compiler below supplies a call with any chosen successors. It does
not yet regenerate a controller cycle. This is work on the five-rule
source. A physical Rule 30 alarm for an unrestricted computation is a
separate question.

## Try a call

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_tail
python -m research.bobbin.logic_return.bobbin_logic_return_tail --front '' --pending 011 --appendants '' 1
python -m research.bobbin.logic_return.bobbin_logic_return_tail --front '' --pending '' --empty --appendants '' 1
python -m unittest tests.python.bobbin.test_bobbin_logic_return_tail
lake build Rule30.BobbinLogicTailResult
```

The [simulator](bobbin_logic_return_tail.py) shares repeated binary
substrings. Each sweep pops every bit present at its start. Only
the five appendants generate new bits. A final check compares every
high and its phase against the expected two stacks and continuation.

| Entry | Operation | Sweeps | State after the call |
| --- | --- | ---: | --- |
| Front 10, pending 01, append 10 on a high | Pop 1 and append 10 | 236 | Front 0, pending 0110 |
| Empty front, pending 011 | Change stacks | 81 | Front 110, empty pending |
| Both empty, pending-empty flag set | Consume both end markers | 81 | No highs, so the binary queue drains |

The first example runs 2,664,175,024,218 binary commands. The
successors in the examples contain the marker words `4` and `04`
so the check sees both returned controls.

## Layout and operations

Keep the unprocessed part of the queue on the active stack. Put
new appendants on the pending stack in reverse order. The logical
queue is the active word followed by the pending word in arrival
order. Both stacks use a true header before every bit and a final
false end marker. Read the framed bits as base-five digits, low
digit first, with true represented by 1 and false by 3.

At a call boundary the write cursor is 3. The high residues are

```text
(030403)^X    middle control    2^Y    terminal control
```

X encodes the active word. Y encodes the reversal of the pending
word. A data pop divides X by five and uses its low digit as the
branch. The middle control prints the new low digits of Y. Every
old 2 produces five copies per pushed digit. If the appendant in
framed reverse order has m digits and value a, the pending register
becomes a + 5^m Y. Both controls can simultaneously change to the
selected successor. This computation needs two control words,
independent of X and Y. The repetition counts do grow exponentially
in the stack lengths.

The first 81 sweeps inspect the header. A data call uses another
81 sweeps plus 37 per framed digit beyond two in the longer branch.
At the end marker there are two cases.

* When a pending word exists, change every pending unit 2 into
  `030403` and print a fresh empty pending stack. This exposes
  the **reversed** pending word. Echo the bits to the other stack,
  then change stacks a second time. The next cyclic-tag instruction
  sees the original arrival order. Neither transfer advances the
  instruction phase.
* When the pending stack is empty, a finite control flag selects
  a path that consumes the lone pending end marker. The remaining
  control vanishes. The flag starts true, becomes false on a
  nonempty appendant and resets after a transfer.

[Multiplier](../../../Rule30/BobbinLogicTailPush.lean) ·
[Simultaneous operation](../../../Rule30/BobbinLogicTailPair.lean) ·
[Compiler](../../../Rule30/BobbinLogicTailCode.lean) ·
[Marker and halt](../../../Rule30/BobbinLogicTailGuard.lean) ·
[Framing](../../../Rule30/BobbinLogicTailFrame.lean)

## Exact remaining search

For each cyclic tag instruction, [Tail.Plan](../../../Rule30/BobbinLogicTailCycle.lean)
has three blocks. Two run the instruction with the two values of
the pending-empty flag. The third echoes data during transfer.
Each block contains a header program and a data program. Each
program is a pair of finite words.

`Tail.check` checks two word transitions for each possible incoming
digit of each program. Each transition specifies the entire exit
phase history and all surviving descendants. That gives 24 checks
per instruction, regardless of input length or elapsed time. A
successful table would make every instruction hand off directly to
the next installed code. In particular, the echo data program must
return its own header program on both branches. The exact
[exhaustion theorem](../../../Rule30/BobbinLogicTailResult.lean)
uses this renewal to cover arbitrary numbers of stack changes and
arbitrary input words on one unmodified binary trajectory.

## Searches for returning echo controls

The header's true branch followed by the data's true branch takes
the last control word back to itself. During the first 87 sweeps
the incoming phase is one. An initial 2 persists under these sweeps,
and initial 4 and 34 alternate. The push then turns all three
possibilities into leading twos. Each further return would multiply
the length of this run by at least 25. Thus the last word must stay
nonempty and avoid all three prefixes on every one of the 87 sweeps.
[Lean proof](../../../Rule30/BobbinLogicTailPrefix.lean).

A separate native search rules out **mass at most 20** for each of
the four control words in this particular echo block. Mass is the
number of emitted highs on the first sweep. Arbitrarily many
initial threes are allowed. This bound is a computational result.

```sh
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/tail_search.cpp -o /tmp/tail-search
python -m research.bobbin.logic_return.bobbin_logic_return_tail --constraints | /tmp/tail-search 20
```

[The search](tail_search.cpp) checks the incoming and outgoing
histories on both branches. It enumerates the first sweep's outputs
in one branch. The other branch's emitted digits differ by the shift
of the entering phase. Each letter acts bijectively on the next
eight phases. Match prefixes to reversed suffixes on those sixteen
coordinates, then replay every surviving candidate through the
remaining phases. The mass-20 search leaves 696, 28, 567 and 486
candidates for data-last, data-middle, test-last and test-middle,
respectively. None matches both complete phase histories. Larger
controls and other choices of phase paths remain open.
