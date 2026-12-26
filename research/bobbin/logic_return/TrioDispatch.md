# A remembered digit selects the next controller

Two arithmetic inputs can already have **equal current operands** while
the first low digit still determines which operation happens next.
The proof runs the five binary appendants on a single initialized queue.
Only the initial unary operand changes between the two rows.

| Starting operand | After call 1 | After call 2 | Call 3 at digit 3 | After call 3 |
|---|---|---|---|---|
| 375k + 128 | 150k + 51 | 90k + 33 | 5x + 3 → 2x + 1 | 36k + 13 |
| 250k + 81 | 150k + 51 | 90k + 33 | 5x + 3 → 3x + 3 | 54k + 21 |

The formulas hold for every natural k. The first two calls use the
[same table](TrioSchedule.md). The second call sees digit 1 on both
paths. By then the different first digits 3 and 1 survive in a pair
of short words around a field of high labels.

## What the cell does

The [cell](../../../Rule30/BobbinLogicTailTrioLatch.lean) has two
spellings. Its surrounding words alone have the same image after one
sweep. They can affect the evolution of the word **between** them.

| Stored digit | Left | Right | Change to first phase inside |
|---|---|---|---|
| 3 | 3331 | 332 | +3 modulo 5 |
| 1 | 0 | 2 | 0 |

Each of two local phase histories writes its digit to both sides,
independently of the old spelling. The interior sees a phase history
depending on the old and new digits. For example, when the new digit
is 1, five labels 1 in the interior become five labels 0 if the old
digit was 3 and disappear if it was 1. The theorem `recall` allows
any number of these groups and proves the result on the binary queue.

The same two sides support arbitrarily many overwrites with no extra
copies of either side. The theorem `iterated` requires the supplied
histories and an interior that passes on each phase. Generating those
histories indefinitely remains open.

## Choosing a full continuation

The [dispatch proof](../../../Rule30/BobbinLogicTailTrioDispatch.lean)
changes the second call's local history to read out the stored digit.
The incoming phases start with `3400010` and the outgoing phases with
`3010011`. Each has 93 trailing zeroes. Both sides disappear during
this read. Their shared interior receives one of two histories.

| Stored digit | First seven interior phases | Phases at the selector |
|---|---|---|
| 3 | 1000010 | 0144320 |
| 1 | 3000010 | 2230100 |

A pair of fixed words maps these two histories to pulses 0 and 2
of the Trio selector and back. They were found by bidirectional
search for simultaneous erased words. The first applied pulse selects
an arbitrary successor text. The outer arithmetic port receives its
usual history on both paths.

The theorem `resume` lets that text install the next program, including
its length and an interior field. The theorem `branched` specializes it
to the two different multipliers above. No external action intervenes
between the first arithmetic step, memory read and selected execution.

[The terminal version](../../../Rule30/BobbinLogicTailTrioDecision.lean)
appends the same test to both choices. Restrict k to multiples of five.
The third result then ends in digit 3 or 1 respectively. The test
erases the remaining operand, leaving either one persistent high or
no high. The binary queue drains on the second path exactly. The
first remains live at every command date.

## The selected command can wait through live arithmetic

The [delayed version](../../../Rule30/BobbinLogicTailTrioDelay.lean)
puts a common schedule between selecting the command and running it.
The initial selector field is independent of the delay and of this
intervening program. Its output stores the selected command in the
two-label alphabet preserved by both arithmetic histories. The common
schedule includes a timer on either side of that field. They release
the command on the last common call.

For example, insert m positive steps of `5x + 3 → 5x + 8` into both
rows of the table. Each adds five, giving a common operand
`90k + 33 + 5m`. The remembered choice now produces `36k + 13 + 2m`
or `54k + 21 + 3m`. The theorem `separated` uses m = n + 1.
The literal length bound `delayedSize` has a fixed term for the
selector and cubic dependence on m for the surrounding controls.
The enclosing schedule still needs m in advance.

## Independent replay

The [binary replay](bobbin_logic_return_tail_trio_dispatch.py) checks
all high labels and the rear cursor after the three calls, without the
terminal. It shares repeated substrings in a directed acyclic graph.
These are literal lengths of the represented queues.

| Operand sequence | Initial bits | Binary commands | Sweeps |
|---|---:|---:|---:|
| 128 → 51 → 33 → 13 | 74,130,176,462,229,588,260 | 209,375,208,334,526,729,660 | 300 |
| 81 → 51 → 33 → 21 | 74,130,176,462,229,586,615 | 220,808,115,949,821,272,260 | 300 |

Only 47 extra copies of the 35-bit unit separate the two inputs.
The large fixed template contains both successor programs. Its use
of a stored bit gives no bound on the cost of a deeper decision
tree. This result still requires a chosen schedule. Exhaustion here
is an intrinsic property of the five-rule queue. A physical Rule 30
realization and an intrinsic Rule 30 halt signal remain open.

~~~sh
lake build Rule30.BobbinLogicTailTrioDecision Rule30.BobbinLogicTailTrioDelay
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_trio_dispatch
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_dispatch --operand 128
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_trio_dispatch --operand 81
~~~
