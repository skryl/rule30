# Polynomial space for scheduled live tests

An initial binary stream can feed an arbitrary finite list of test
addresses in one unedited five-rule queue. The addresses are fixed.
The decision at each test comes from the length of the bank the
previous tests produced. A future test's operands update on every
earlier decision.

The [decision tree](CyclerTwinStreamTree.md) can choose its next
address separately in each branch. Its static program grows
exponentially. Here the two histories share the same waiting program.
This gives a polynomial bound on the **literal binary initialization**
for a fixed continuation. It still takes a prescribed number of
test slots.

## What a test does

First use the [stream operations](CyclerTwinStream.md) on a seed
bank `v` and a binary input `w`. For each successive address `a`, compare
the current bank length with `a` modulo five. Apply the following
substitution to every retained copy. The complement before the
stream update accounts for the difference from the earlier tree.

| Outcome | Decision | Replace 0 by | Replace 1 by | Counts from (x,y) |
| --- | --- | --- | --- | --- |
| Equal | 0 | 01 | 0 | (x+y,x) |
| Different | 1 | 1 | 10 | (y,x+y) |

The last updated bank can enter an arbitrary fixed
[continuation](CyclerTwinStreamRepeat.md). This includes a five-way
choice based on the live total. With `k` initial bits and `n` tests the
bank reaches the final template at exactly `5k + 74n` sweeps. After
another 98 sweeps the general continuation has delivered its result.
These are sweep counts. A sweep consumes the queue present at its
start and its cost in binary commands depends on the data.

## Waiting through either decision

Of each 74-sweep lap the first 68 entering phases at a waiting
field are zero. The last six are different. The following table
gives three local histories for the same two possible decisions.

| Decision | Dormant field | Activated field | Updating bank |
| --- | --- | --- | --- |
| 0 | 004010 | 000010 | 044301 |
| 1 | 401000 | 401010 | 443010 |

Each dormant history preserves the two labels 1 and 2 individually.
Both activation histories preserve them for four sweeps. The last
two sweeps turn 1 into a phase advance and use 2 to write one output
label. Any fixed text has an encoding in this alphabet of at most
five times its length plus four. The same two short connectors
`31033000033` and `31000033000033` change the dormant histories
into the active ones and back. They disappear. Additional fixed
controls account for the 68 preceding sweeps.

This uses the balanced delay construction from the
[circuit processor](Processor.md) with new six-phase histories and a
shorter payload encoding. To release a text after `m+1` laps put `j = floor(m/2)`. Start with
the following three fields, built recursively.

1. Open the connector after `j` laps.
2. Store the remaining `m−j` lap program as a word of 1s and 2s.
3. Supply the closing connector after `j` laps.

The middle word survives all first `j` decisions, whatever they are.
The next lap releases the remaining program. No decision history
was an argument to this construction. The size recurrence has two
half-size connector terms and at most five copies of a half-size
payload term. [The cubic bound](../../../Rule30/BobbinLogicReturnCyclerTwinStreamCubic.lean)
includes all three.

A pair of ports due on each successive lap gives each bank its
updating history on that lap. The five copies needed by the current
test deliver its count trains and are consumed. Every later test waits
to the left of this test. The current test returns the shifted
history needed for the entire queue, with no additional clock or
reader steering it.

## Resources and limitations

With a fixed output template the explicit initial length is

```
O((length(v) + (k+1)^4) (n+1)^5).
```

Each delayed application costs at most quartic in `n`. There are
`n` scheduled tests. With one final bank the complete initialization
contains exactly `1 + 5n` copies of the original seed. The compiler
does not supply any of the updated banks as inputs.

The decisions in this construction have a separate, exact **25-state
description**. The two counts modulo five suffice for every address
in the list. At a constant address zero the decision sequence has
period dividing 16 after one test. At any other constant address the
period divides 18 after three tests. This restriction concerns the
decisions. The complete bank remains live and can keep growing.

Neither polynomial preparation nor that growth removes the horizon.
Replenishing consumed slots or providing another recurrent controller
remains open. These are source theorems. No physical Rule 30 alarm
or complexity-class bound for Rule 30 follows from the replay.

## Binary check

Both examples use seed `01` and five tests at address zero. Each
installation contains 1,652,926,610 binary cells. Every binary
command uses the original five appendants. The replay shares equal
substrings in a concatenation DAG and checks the entire final bank.
The individual test totals are the independently calculated trajectory
for comparison.

| Stream | Consecutive test totals | Decisions | Final length | Sweeps | Commands |
| --- | --- | --- | ---: | ---: | ---: |
| 01 | 5, 7, 9, 16, 25 | 01110 | 34 | 380 | 96,728,894,620 |
| 00 | 4, 5, 6, 7, 13 | 10111 | 20 | 380 | 96,727,035,395 |

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_store 01 00000
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_store 00 00000
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_twin_stream_store
```

## Lean

The namespace is
`Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store`.
The files prefixed by `Rule30/BobbinLogicReturnCyclerTwinStream` contain
the following results.

| Suffix | Main statements |
| --- | --- |
| Dormant, Timer, Cubic | `emit`, `service`, `cubic` |
| Ports, Event, Reserve | `act`, `eventOK`, `evolving`, `reached` |
| Agenda, Chronicle | `fires`, `stock`, `dispatch`, `launch`, `future`, `halt`, `handoff` |
| Rate, Polynomial | `setupPrice`, `polynomial`, `plain` |
| Shadow, Period | `count`, `finite`, `sameBits`, `cycle`, `periodic` |
