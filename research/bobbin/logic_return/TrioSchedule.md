# Carrying an intact field through live affine updates

The [Trio](Trio.md) register supports a finite schedule of two-way
arithmetic operations with **cubic literal control size**. An independent
binary word of any length survives the entire schedule unchanged. The
same schedule works for every initial operand for which the calls stay
on the two live digits, 3 and 1.

Each operation has a fixed time of 100 sweeps. It can supply different
multipliers and offsets on the two branches, subject to fitting the
[Trio clock](../../../Rule30/BobbinLogicTailTrioCall.lean). The example
below uses two identical operations.

| Current operand | Next operand |
|---|---|
| 5x+3 | 2x+1 |
| 5x+1 | 3x+3 |

The operator sequence and its length are supplied in advance. Which
branch executes on each call depends on the operand produced by earlier
calls. This construction has no provision for a fourth digit, a third
live arm, or unbounded renewal of its ports. The
[arbitrary-slope compiler](CyclerTwinProductDigit.md) retains its wider
choice of coefficients and three active digits.

## A computed result selects the next operation

The [two-call theorem](../../../Rule30/BobbinLogicTailTrioCarry.lean)
works for an arbitrary independent binary field. These
[replays](bobbin_logic_return_tail_trio_schedule.py) use `01001`. All
high labels and the final rear cursor are checked after the original
five binary appendants run on one input. The replay shares repeated
substrings to avoid expanding the full queue.

| Operand sequence | Initial bits | Sweeps | Binary commands | Final field |
|---|---:|---:|---:|---|
| 8 → 3 → 1 | 62,594,306,900 | 200 | 2,652,997,957,905 | 01001 |
| 3 → 1 → 3 | 62,594,306,725 | 200 | 2,654,889,229,780 | 01001 |

The second operands select different multipliers. The initial controls
and field are identical. The five extra copies of `0013223` in the
first input account for the 175-bit difference.

## How the next controls arrive

An operand x occupies x copies of `0013223` and the rear starts at
zero. At the central field the two [adapters](../../../Rule30/BobbinLogicTailTrioHold.lean)
change the seven-phase histories as follows.

| Live digit | External phases | Local phases |
|---|---|---|
| 3 | 0144320 | 0010400 |
| 1 | 1123300 | 1040000 |

The adapters take 44 and 33 high labels. The one on the right undoes
the phase change. Both vanish. Appending 93 zero phases gives two
100-sweep histories that preserve each label 0 and 2 individually.
The [port theorem](../../../Rule30/BobbinLogicTailTrioPort.lean) lets
any field run under those histories while the operand is updated. A
word of 0s and 2s passes through literally, with one high per bit.

For [scheduled release](../../../Rule30/BobbinLogicTailTrioRelease.lean),
two fixed connectors change just the last two local phases to 2,0
and back. At phase 2, a label 0 emits 2 and a label 2 emits 3. The
next sweep erases each 3 and advances the writing phase. Each
remaining 2 writes one label relative to the current phase. Thus any
target word of m labels can be packed in at most 5m+4 binary-field
labels. The same word is decoded on either branch.

The [timer](../../../Rule30/BobbinLogicTailTrioTimer.lean) follows
the [balanced waiting scheme](CyclerTwinStreamStore.md). A delay of
n+1 calls splits n into almost equal halves. Delay each connector for
the first half. Between them put a packed copy of a timer for the
second half. On the activation call it releases the remaining timer.
These steps survive arbitrary mixtures of the two branch histories.

A full [program](../../../Rule30/BobbinLogicTailTrioSchedule.lean)
also splits its calls in half. During the first half, keep both
controls of the second half in delayed fields. For this outer delay
the payload is packed only once. Just the two fixed connectors are
delayed recursively. At the last call of the first half they release
the new controls on either side of the unchanged data.

## Literal cost and limits

For a family of instructions with bounded individual control widths
the [cost proof](../../../Rule30/BobbinLogicTailTrioCost.lean) gives
a constant C independent of the input and of all outcomes. An n-call
schedule with operand x and m bits to preserve has at most

```text
35x + C(n+1)^3 + 5m
```

initial binary cells. If the final step is to deliver an arbitrary
word of m high labels instead, a similar bound has the term 25m.
The constants are large, as the two replays illustrate. The result
does not bound the length of intermediate queues or binary command
time by the same polynomial. Fresh controls are still stored in the
initial configuration. This is a five-appendant source result.
An autonomous Rule 30 interpreter remains open.

~~~sh
lake build Rule30.BobbinLogicTailTrioCarry
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_schedule
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule --operand 8
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_schedule --operand 3
~~~
