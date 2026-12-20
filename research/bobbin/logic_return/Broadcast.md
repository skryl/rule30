# Independent senders on one five-rule queue

A finite number of senders can each carry a deadline, a bit and a
program. They can be in any spatial order. For distinct nonnegative
deadlines the queue writes their bits **in time order**, most significant
first. The last sender runs its own program with this number as input.

Every sender sees only its own triple and the number of other senders at
installation. The installer has no comparison, sort or precomputed
winner. All events, register updates and program selection happen in the
ordinary binary five-rule Bobbin source. This is a finite program. A
reusable controller and a physical Rule 30 implementation of this
interface remain open.

## A pulse from either side

A sweep processes every bit present at its start. On each of six sweeps
record the write cursor where the descendants of a receiver begin. The
three histories in the table select three independent output words.

| Situation at a receiver | Incoming history | Outgoing history | Output |
| --- | --- | --- | --- |
| Silence | 444444 | 444444 | First word |
| Sender to the right | 431430 | 431430 | Second word |
| Sender to the left | 314304 | 314304 | Third word |

A receiver can appear on either side of a sender. Each receiver preserves
its entire local history, so adding any number of receivers works without
retuning the signal. A sender converts the second history to the third.
The histories differ by the one-place shift required to close a
whole-queue sweep. There is no separate right-to-left traversal.

[The packet proof](../../../Rule30/BobbinLogicReturnBroadcast.lean)
checks fifteen words, one for each choice of mode and output digit. Each
prints that digit exactly in its own mode and vanishes in the other two.
[Concatenation](../../../Rule30/BobbinLogicReturnBroadcastWord.lean)
gives the receiver for arbitrary words. These are full successor words,
so a receiver can change its future behavior in response to a pulse.

## Sorting the bits

A timer tracks its own remaining delay and the count of other senders.
A pending timer lowers the delay every round. On a pulse from either
side it also lowers the count. At delay zero it sends its bit and
disappears. A sender whose count is zero additionally writes its program.

Each round lasts 29 sweeps. The extra 23 sweeps extend the three
histories so a block of high residues equal to one behaves as a register.
It stays unchanged on silence and doubles on a pulse from either side.
The register can be split among any number of gaps. A sender writes one
more high for a set bit. If the total count was `x`, it becomes
`2*x + bit`. Distinct deadlines ensure at most one sender per round.

For example, place the following three timers in the displayed order.

| Position | Deadline | Bit | Continuation |
| --- | --- | --- | --- |
| Left | 0 | 1 | Keep growing |
| Middle | 2 | 0 | Drain if the register is 1 modulo 5 |
| Right | 1 | 1 | Drain |

The left bit writes 1. The right bit makes 3. The middle bit makes 6 and
releases its program with four ones to its left and two to its right.
At cursor four a leading one comes back at the rear as another one.
After those four highs circulate, the continuation precedes the entire
register. This is a cut in the same binary run. No reader moves the
program or chooses a branch. Six more sweeps deliver the usual
[unary program entry](Race.md). Since 6 is 1 modulo 5, this example
drains.

The Lean proof handles arbitrary finite inputs, including gaps in time.

* [Mix](../../../Rule30/BobbinLogicReturnBroadcastMix.lean) tracks register
  fragments between timers.
* [Timer](../../../Rule30/BobbinLogicReturnBroadcastTimer.lean) and
  [Write](../../../Rule30/BobbinLogicReturnBroadcastWrite.lean) verify
  the local update and a complete round.
* [Next](../../../Rule30/BobbinLogicReturnBroadcastNext.lean) and
  [Sort](../../../Rule30/BobbinLogicReturnBroadcastSort.lean) prove the
  next date is minimal and the last program appears after exactly
  `29*(last date + 1)` sweeps.
* [Source](../../../Rule30/BobbinLogicReturnBroadcastSource.lean) proves
  the binary handoff and the exact exhaustion test.
* [Result](../../../Rule30/BobbinLogicReturnBroadcastResult.lean) compares
  the unsorted installation with a reference merge sort in
  `Broadcast.execute` and `Broadcast.decides`.

## Replay

From the repository root run

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_broadcast
python -m unittest tests.python.bobbin.test_bobbin_logic_return_broadcast
lake build Rule30.BobbinLogicReturnBroadcastResult
```

The default example uses 308,764,961,515,639 initial binary bits. The
compressed replay reaches a queue with no highs after 544,402,973,158,304
source commands. That includes 114 complete sweeps and one partial
sweep. It stores repeated substrings once and applies only the five
binary appendants during execution. The replay's reference sort checks
the output. A real uncompressed tape would be costly even for three
events, and the timer encoding grows rapidly with delay.

To try another example, repeat `--event DATE BIT MASK`. Bit number
`r` of the five-bit mask selects drainage at residue `r`. The mask of
the last event runs. The command below produces register 3 and grows.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_broadcast \
  --event 1 1 31 --event 0 0 1 --event 2 1 1
```
