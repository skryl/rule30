# One computed choice, unbounded updates and a local head test

The [first instruction](CyclerRelay.md) adds k to n. In these two
constructions that **updated count** selects what happens forever
afterwards. The finite launch ends at sweep 6k + 42. No bound on the
subsequent number of updates appears in the initial queue.

These are results for the binary five-rule Bobbin source. They require
(n + k) mod 5 to be either 0 or 2. The register mode becomes fixed at
launch. There is no second conditional transfer, universal interpreter
or stationary Rule 30 alarm here.

## Hold or increment forever

The second register starts at an arbitrary independent m. Its representation
uses the ordered positions of highs modulo five. We call these positions
labels. Thus `1^m 2` means m highs at label 1 and one at label 2.

| (n + k) mod 5 | Write position | State j updates after launch | Sweeps per update |
|---:|---:|---|---:|
| 0 | 0 | `1^m 2` | 2 |
| 2 | 4 | `1^(m+j) 2` | 3 |

At position 0 the labels 1 and 2 swap and swap back. At position 4
each 1 emits another 1. The terminal marker becomes 0, then 4,
then `12`. The final step therefore appends one stored unit and
recreates the terminal marker. [Head.issued, moving and quiet](../../../Rule30/BobbinLogicReturnCyclerRelayHead.lean)
prove these equations including the transfer into either mode.

A sweep consumes all bits present in the queue at its beginning. It may
take many individual commands, even after the mode has become fixed.

## Detecting the choice at the source head

Check the head bit on every individual command. Start a comparison on
every phase-four command, including during startup. The word to match is

```text
(00100 repeated d times) followed by 1
```

For a fixed k the same word works for all permitted n and all m.
No register parser or sweep index is required at observation time. On
hold the word **never** matches. On increment it matches arbitrarily
late. A match can finish only after launch.

For k = 2 the compressed binary replay obtains d = 14, a 71-command
test. Starting at k = 2, m = 3 gives the following examples. Command
positions are zero-based.

| n | n + k | Initial bits | Commands before launch | First matching end position |
|---:|---:|---:|---:|---:|
| 3 | 5 | 19,132,835 | 732,402,211 | None |
| 5 | 7 | 19,132,845 | 732,275,001 | 732,276,659 |

The next two matching ends are 732,276,894 and 732,277,144. The
increasing gaps come from the growing register. The command phase comes
from the ordinary period-five source clock. The observer never inserts
a command into the running machine.

### Why startup cannot trigger the detector

Record the phase of each consumed **high** in chronological order.
[Head.reduced](../../../Rule30/BobbinLogicReturnCyclerRelayHeadSmall.lean)
shows how to check just two finite startups.

1. For each possible mode take m = 0 and the smallest legal n in
   0 through 4 producing that mode. For k = 2 these n values are 3
   and 0.
2. Find the longest uninterrupted run of label 1 in either startup
   record. Choose d one larger. Both peaks in this example are 13.
3. Increasing m or adding a multiple of five to n can only insert
   extra labels **other than 1** into that record. Those insertions
   cannot create a longer run.

The two operands stay on paths using only labels 0, 2 and 3 while
the choice is being formed. The proof tracks their whole histories,
including the extra threes that disappear after the first register is
read. The [label count](../../../Rule30/BobbinLogicReturnCyclerRelayHeadStart.lean)
and the [subsequence proof](../../../Rule30/BobbinLogicReturnCyclerRelayHeadLog.lean)
together give the bound. The aligned binary pattern would require d
consecutive highs of label 1 and then a high of label 4. The first
requirement rules out a match finishing during startup. After launch,
the holding mode has no high of label 4. The incrementing mode emits
arbitrarily long stretches of `00100` followed by `10000`, at exactly
the required phase.

[Head.alarm](../../../Rule30/BobbinLogicReturnCyclerRelayHeadWindow.lean)
and [Head.recognizes, startsClean and live](../../../Rule30/BobbinLogicReturnCyclerRelayHeadPattern.lean)
prove the input-independent threshold formula and the all-time
conclusions. The numerical peak 13 is from the replay, not a Lean
evaluation of the two long startup records.

A simpler test works if earlier transients are allowed.
[Head.localTest](../../../Rule30/BobbinLogicReturnCyclerRelayHeadLocal.lean)
proves two adjacent high bits occur at the queue head infinitely often
exactly on increment. That test does not even inspect the phase.

## Simultaneous selected rates

A different continuation holds an arbitrary finite list of independently
loaded counters. For each input x choose two nonnegative rates. The same
live branch selects one rate r for every counter. The rates may differ
across counters, and either choice may be zero.

The source advances at write position four. A leading 2 carries the
reference time. Each register begins as `1^x 0^r 2`. After 3j sweeps
each non-one marker has gained j ones immediately before it. Count the
ones between successive twos and subtract the leading reference count j.
The result is x + rj. These decoded values describe the source state.
No subtraction is performed by the running queue.

| Selected mode | Launch | Update 1 | Update 2 | Update 3 |
|---|---|---|---|---|
| Rates 0, 2, 1 | 3, 7, 4 | 3, 9, 5 | 3, 11, 6 | 3, 13, 7 |
| Rates 3, 1, 0 | 3, 7, 4 | 6, 8, 4 | 9, 9, 4 | 12, 10, 4 |

[Rates.orbit](../../../Rule30/BobbinLogicReturnCyclerRelayRates.lean)
and [Rates.every](../../../Rule30/BobbinLogicReturnCyclerRelayValues.lean)
hold for every j on the same binary queue. An optional final marker
reports the chosen mode in the second bit from the rear, sampled at sweep
boundaries starting one sweep after launch. This gives 000 repeated
or 100 repeated without changing the decoded counters.
[Rates.taggedValues and signal](../../../Rule30/BobbinLogicReturnCyclerRelayBeat.lean)
cover that variant. This rear observation needs sweep boundaries.
The earlier head-pattern construction has a different continuation.

## Routing an independent operand

The addend can itself be a live, arbitrarily large operand. In this
variant load three independent numbers x, y, z per lane. Each occurs
once as a run of ordinary highs. The controller chooses whether y
keeps adding into x or into z. Only two routing bits per lane are
required to specify what each branch should do. Those bits and the
launch fields are independent of all three magnitudes.

| Route | Left accumulator at j | Right accumulator at j | Addend |
|---|---:|---:|---:|
| Left | x + jy | z | y |
| Right | x | z + jy | y |

The last steering sweep converts the x and z runs to label 1 and the
y run to label 0. The branch places a separator 2 before or after the
y run, assigning it to one of the accumulators. Every three sweeps
each zero writes a further one and keeps the zero. Reading the ones
with reference subtraction gives the accumulator, and counting the
zeros gives its current addend.

The [installation](../../../Rule30/BobbinLogicReturnCyclerRelayRouter.lean)
proves the literal one-copy input layout and the trajectory on every
later round. [Router.again](../../../Rule30/BobbinLogicReturnCyclerRelayRouterStep.lean)
proves that each pair of readout values (a,r) becomes (a+r,r) at the
next checkpoint, without consulting the earlier branch or inputs in
that update. The controller still cannot reroute the addend later.

With k=2, x=7, y=4, z=1, n=3 sends y to the right. The accumulator
pairs are (7,1), (7,5), (7,9), (7,13). Changing n to 5 sends y to
the left, giving (7,1), (11,1), (15,1), (19,1).

## Reproduce

The [runner](bobbin_logic_return_cycler_head.py) shares repeated binary
subwords and evaluates the five literal appendants. It measures the
startup peaks by joining summaries in consumption order. The finite
checks include windows crossing the end of startup. The `--rounds`
option limits how long the replay observes the queue after launch.
It has no effect on the queue supplied.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_head 2 3 3
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_head 2 5 3
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_head 2 5 3 --bank --rounds 3
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_head 2 5 4 --router --rounds 3
python -m unittest tests.python.bobbin.test_bobbin_logic_return_cycler_head
lake build Rule30.BobbinLogicReturnCyclerRelayRouterStep
lake build Rule30.BobbinLogicReturnCyclerRelayHeadPattern Rule30.BobbinLogicReturnCyclerRelayBeat
```
