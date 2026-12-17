# Independent queue bits and a live NOR result

Keep the [Bobbin](../overview/README.md) cyclic tag program fixed.
Its appendants are `10000, 00100, 01000, 0, 00110`. Every step pops
one bit. A one appends the selected word. The instruction advances
even on a zero. Number steps from zero, with the starting tape at
step zero.

Use the five-bit words X = `01000` and Y = `00100` for 0 and 1.
Write A and B for independent choices of these words.

## Arbitrary memory strings

Each five steps read one record and append its complement, leaving
all other records intact. Thus a tape encoding `0110` gives successive
passes `0110`, `1001`, `0110`. The [array proof](../../../Rule30/ForwardLoomBobbinStore.lean)
covers any finite string, any position, and any number of passes. An
array of n records supports all 2ⁿ strings. This particular operating
mode never exceeds n complete records at the five-step boundaries.

The [moving Queue](../../compass_queue/overview/README.md) realizes these exact tapes on
one Rule 30 trajectory per input with the same program and two blank
backgrounds for **all** lengths. The [cell proof](../../../Rule30/ForwardLoomBobbinLogicTap.lean)
gives a single moving tap at each authenticated visit. The offsets
depend on the pop count. An external reader still locates the visits.

## Two ways for the bits to interact

The initial string `AB0` computes NAND by exhaustion. On input 11
the entire configuration returns after five steps. All other inputs
empty. [Logic.exact](../../../Rule30/ForwardLoomBobbinLogic.lean) gives the
first empty time and [Logic.nand](../../../Rule30/ForwardLoomBobbinLogicResult.lean)
connects it to the moving report.

For an answer that remains **inside** the running queue, use
`A1011B0`. At step 80 the tape is exactly `010` followed by the NOR
record and one trailing zero. Three further pops bring the result
to the head. Its two variable bits control which appendant is written.
No external intervention changes the trajectory.

| AB | NAND empty step | NOR tape at 80 | Head record at 83 | Word written by 86 |
| --- | ---: | --- | --- | --- |
| 00 | 23 | 010001000 | Y = 1 | 10000 |
| 01 | 28 | 010010000 | X = 0 | 00110 |
| 10 | 33 | 010010000 | X = 0 | 00110 |
| 11 | Never | 010010000 | X = 0 | 00110 |

The [source proof](../../../Rule30/ForwardLoomBobbinNor.lean) checks the four
complete tapes and continued execution. [Logic.feedback](../../../Rule30/ForwardLoomBobbinLogicResult.lean)
identifies the output at a real Rule 30 cell, then the exact later row
containing the appendant determined by that reading. It verifies the
time order. The observation describes the computation and does not
write the result back.

The NOR record reaches the head at phase **3**, while the original
gate starts at phase **0**. It is followed by a particular suffix.
Reusing the result for this one write leaves open how to route it
to an arbitrary subsequent gate. A [separate stationary circuit](../../hidden_tile/holly_apex_bank/README.md)
does feed one NAND into another, using four bits of register space.
Neither result establishes universality.

## Reproduce

```sh
make bobbin_search
./bobbin_search
./bobbin_search --scalar
python -m research forward_loom_bobbin_logic --bits 0110
python -m unittest discover -s tests -p test_forward_loom_bobbin_logic.py
lake build Rule30.ForwardLoomBobbinLogicResult
```

The [search](../../../native/bobbin_search.cpp) tests all four input pairs together
using AVX2 where available. It varies literal context around A and B
and accepts only a live NOR record with an identical surrounding tape.
It stops individual trials at 150 commands, exhaustion or more than
59 bits. The [tests](../../../tests/python/forward_loom_bobbin/test_forward_loom_bobbin_logic.py) compare
the scalar and optimized searches and independently replay the cyclic
tag semantics. The physical dates are computed from the verified
queue law. Those enormous light cones were not simulated directly.
