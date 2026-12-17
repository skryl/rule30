# A distant operand for a repeating selector

Two independent bits can start arbitrarily far apart. A single Rule 30
orbit brings them to a common controller, selects one of them by the
near datum, then computes their NAND. The controller returns every
five ticks forever. Each return has an exact description of the whole
row, including the growing register to the right.

The first three gates have a proved interpretation on the original
operands. At later returns the gate uses a raw cell of the evolving
register. The open problem is to control which older logical value
that cell represents.

## Encoding and arrival

Choose any positive integer `m` and put `T = 8m`. Sites are numbered
from left to right. Start with the following arrangement.

| Sites | Initial contents |
| --- | --- |
| Left of `−T` | Waiting controller for distance `2T` |
| `−T` | Near bit `a` |
| `−T+1` through `T−1` | Zero |
| `T` through `T+3` | Route `b`, inversion `c`, far bit `d`, marker `1` |
| Starting at `T+4` | Any finite word, then zeros |

The controller depends only on the distance. Its six cells immediately
left of the near bit read `110001` in increasing site order. Beyond
`1 + 22T` cells the left exterior is always the same 29-bit period,
the low 29 bits of 175055832 read low bit first going outwards.
The right exterior is always zero. An effective construction winds
back the desired left controller through a blank gap. At odd ticks a
change of near bit may change the innermost controller cell. A
neighboring one masks this difference and the controller agrees
again at the end of each pair of ticks.

Monitor fixed sites `−6..3` on **every tick**. Require `110001` at
`−6..−1` and at least one set bit at `1..3`. The first hit is exactly
tick `T`. The test has no clock input. The marker makes arrival
mandatory, so this detects the arrival of encoded data, without
deciding whether an arbitrary computation halts.

At tick `T+5` the value at site `−1` is

```
if b then a else if c then NOT a else NOT d.
```

Fixing `c=0` lets a remote control bit choose between the near bit
and the complemented far bit. Alternatively a command can implement
any one-input Boolean map on `a`.

| Map | b | c | d |
| --- | --- | --- | --- |
| Constant zero | 0 | 0 | 1 |
| Identity | 1 | 0 | 0 |
| Complement | 0 | 1 | 0 |
| Constant one | 0 | 0 | 0 |

## Transport, select and combine

Set `b=0`, `c=1`, and leave `a`, `d` and the whole extra word free.
Read a triple at tick `T+5n` starting at site `−n`. The middle bit
selects the left bit on one, the right bit on zero. The gate writes
the complement of the selected bit as the next record.

| n | Record | Selector | Alternative |
| --- | --- | --- | --- |
| 0 | a | 1 | 1 |
| 1 | ¬a | a | d |
| 2 | a ∨ ¬d | ¬a ∧ d | a ∧ d |
| 3 | ¬(a ∧ d) | a ∧ d | raw |

The result of the first gate and both original operands therefore
coexist in three adjacent cells. In the second gate `a=1` selects
the earlier result and `a=0` selects the transported far datum.
The third gate uses a decision involving both original bits.

To see why arbitrary trailing words work, follow the leading edge
of the incoming `1,d,1`. After eight ticks its first eight cells pack
to 19 for `d=0` or 123 for `d=1`, with the leftmost cell in bit zero.
Both patterns recur on every eight-tick advance through the gap.
Lean checks all 32 possible five-bit extensions for both values of
`d`, the two recurrences and the two-gate transition for all choices
of the next two trailing bits. Induction handles the distance.

## Every later round

At tick `T+5n` the whole left rail at site `−n−1` and below is a
one followed outwards by the same period of 29. Pack the right part
starting at site `−n` into a natural number `w[n]`, low bit first.
With `H(x) = x XOR ((x >> 1) OR (x >> 2))`, the recurrence is

```
w[n+1] = H^5(35 + 64 w[n])
```

The superscript denotes iteration. The controller imposes no restriction
on the right word for this transition. From round two onwards, the
selector is always the complement of the record. Thus each new record
is the NAND of the current record and the current alternative. Six
bits are added to the length at every round. For every age `k`,

```
w[n+k] >> (6k) = H^(5k)(w[n]).
```

The finite-word inverse of `H` gives an external decoder for every
old word. This proves that information survives. Only the current
triple is guaranteed to feed the physical selector. A second scan
of arbitrary distance chosen by computed data remains open.

## Proofs and replay

All names below are in `Rule30.HeadDispatch`.

| Lean module | Main result |
| --- | --- |
| [WatchHeadDispatch](../../../Rule30/WatchHeadDispatch.lean) | `arrival`, `first`, `silent` for the moving reader |
| [WatchHeadSelect](../../../Rule30/WatchHeadSelect.lean) | `Header.fire`, `dispatch`, `programmed` |
| [WatchHeadWheel](../../../Rule30/WatchHeadWheel.lean) | `Ready.forever`, `Ready.operation`, `Ready.reuse` |
| [WatchHeadWind](../../../Rule30/WatchHeadWind.lean) | `arm.tail`, `paired`, `armed` |
| [WatchHeadArrival](../../../Rule30/WatchHeadArrival.lean) | `Header.station`, `activated`, `answer` |
| [WatchHeadProcessor](../../../Rule30/WatchHeadProcessor.lean) | `Input.first`, `Input.ready`, `Input.result`, `Input.branch` |
| [WatchHeadLogic](../../../Rule30/WatchHeadLogic.lean) | `incoming`, `Input.operand`, `Input.logic` |
| [WatchHeadLedger](../../../Rule30/WatchHeadLedger.lean) | `Input.whole`, `Input.loop`, `Input.grows`, `Input.recover`, `Input.original` |

```sh
python3 -m research watch_head_dispatch 512 0 0 1 1 --extra 0xdeadbeef --rounds 3
python3 -m unittest discover -s tests -p 'test_watch_head_dispatch.py'
```

This example receives a bit from site 4098 with the near bit at
site −4096. The first signal arrives at tick 4096. The three gate
results are 1, 0 and 1. The replay compares independent left-edge
and pulse calculations against direct evolution of the initial row.
A separate diagnostic test flips a cell after arrival to check which
operand is selected. The construction itself has no intervention.
