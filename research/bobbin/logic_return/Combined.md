# A controller budget independent of the passive stores

For the [one-word stack](Ages.md), a shared controller that pops
either bit must emit **at least 21 highs on its first sweep**.
This is a native search result with Lean-verified rejection criteria.
It allows any output control, including no output, and any number of
sweeps. It applies to the five-rule Bobbin source, with cursor 3,
U = 030403 and low digits 3 and 1. Other encodings remain open.

The budget also applies when several controls are separated by
passive stores. A passive segment may be large and change arbitrarily,
provided that its outgoing phases equal its incoming phases. Erase
every such segment and concatenate the controls. The resulting
controller must pass exactly the same phase test. This
[erasure rule](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismCompression.lean)
does not assume V = 2, multiplication by five, an echo operation,
a live terminal or any particular division into middle and terminal.
For the [joint search](Joint.md), this bounds the sum of the two
control budgets, while that search gives a stronger bound on certain
splits of the total.

## Testing one control

Simulate three segments together, keeping a separate word for each.

| Segment | Initial word | Target word |
| --- | --- | --- |
| Head | U³ for zero or U for one | Empty |
| Bulk | U⁵ | U |
| Control | C | Arbitrary |

The bulk segment must preserve its entering phase on every sweep.
That is why one copy represents any number of copies, even none.
The phase leaving the control becomes the next phase at the head.
Start and finish at 3.

[Combined.exactReplay](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismCombined.lean)
equates successful replay at any given duration with the three
segment conditions. The theorem `pop` then gives an ordinary
source operation for every remaining stack width. The known
[81-sweep controller](Ages.md) supplies a positive example.

A failed phase preservation is permanent evidence against this
operation. So is reaching phase 4 with no 3 in the head or control.
They will continue to contain no 3 and the phase cannot return to 3
while the bulk stays neutral. A timeout alone leaves the case open.

## Search

One sweep of C at cursor zero returns a cursor displacement and a
word of highs. Together they determine C's behavior in every
context from the next sweep onward. Both data calls force displacement
4 and one of fifteen pairs of ten-phase paths.
[Combined.screened](../../../Rule30/BobbinLogicReturnCallsAgesDirectPrismCompression.lean)
proves these conditions for all control words and durations.

The [native search](tail_search.cpp) matches both paths by splitting
each normalized word into two halves. The [replay](bobbin_logic_return_combined.py)
checks every full match and runs both autonomous data calls.

```sh
g++ -std=c++17 -O3 -march=native research/bobbin/logic_return/tail_search.cpp -o /tmp/tail-search
python -m research.bobbin.logic_return.bobbin_logic_return_combined --runner /tmp/tail-search --mass 20
python -m unittest tests.python.bobbin.test_bobbin_logic_return_combined
lake build Rule30.BobbinLogicReturnCallsAgesDirectPrismCompression
```

Of 71,326 normalized controls matching both paths, every one failed
at least one arm. The two arms produced 105,056 permanent locks and
37,596 failures of bulk phase preservation. The last first rejection
occurred 13 sweeps after installation. The sweep count is an observed
bound on rejection time for this search, separate from the allowed
duration of a successful call.
