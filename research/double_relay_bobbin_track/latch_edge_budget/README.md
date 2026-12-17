# Counting through missing high pulses

A [single deletion](../latch_edge_erase/README.md)
can make a nonhalting Script input look terminal to the two-high
test. With a known bound k on missing highs, count matches instead.
[Edge.Script.receiver](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeBudgetScript.lean)
proves that an external listener of **8(k + 2) states** eventually
latches exactly on halting inputs. It may miss an arbitrary initial
prefix before starting cold. Every retained high has the same unknown
transport delay.

## The listener

Keep the elapsed time modulo seven since the last received pulse,
with an eighth state for no prior pulse. Initialize the count to
zero. At each tick

* If there is no pulse, advance the timer by one modulo seven, leaving
  the initial no-pulse state unchanged.
* On a pulse, check the timer. A value of 5 on the prepared Queue
  or 3 on the literal installation earns one point. Set the timer
  to one for the next tick.
* Stop counting at k + 1 and keep the alarm on from that point.

[Budget.unique](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeBudgetState.lean)
checks the finite state encoding. `Budget.exact` proves that every
point is exactly a matching elapsed residue between consecutive
received highs, including at an arbitrary start with no prior phase.

## Loss accounting

[Budget.Feed](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeBudgetCost.lean)
requires authentic pulses only. After the cold start, every missing
high must have a date in a list of at most k entries. The listener
never sees that list. On a nonhalting run each observed match must
contain a deleted high strictly between its endpoints. Distinct
observed intervals have disjoint interiors, so the total score is
at most k.

The count threshold is sharp. [Edge.Script.sharp](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeBudgetSharp.lean)
constructs exactly k omissions giving exactly k matches on **every**
nonhalting input. The first omission can be arbitrarily late and a
prescribed minimum time can separate the omissions. This proves a
lower bound for the count threshold, without claiming minimality of
the state count.

On a halting run, take any 2k + 1 disjoint genuine matching pairs
after the start. Each lost pulse spoils at most one pair, so at
least k + 1 remain. [Budget.Feed.complete](../../../Rule30/DoubleRelayBobbinTrackLatchEdgeBudgetMatch.lean)
proves that the alarm is on immediately after the last of these pairs.
For a terminal singleton at original command i, the pairs start at
i + 20 + 40j and end at i + 34 + 40j. If listening by the first such
start, `Budget.deadline` bounds detection by the tick after the
Walker high corresponding to original command i + 80k + 34.

## Replay

```sh
python3 -m research double_relay_bobbin_track_latch_edge_budget --budget 2 --literal
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch_edge_budget.py'
```

On payload 001, the live example loses highs 23 and 38 and reaches
score two. The singleton loses highs 2 and 6 and reaches score three.
The tests enumerate every set of up to three erasures across the
corresponding deadline windows, check tick-by-tick transitions against
skipping quiet ticks, and exhibit tight deadlines on the singleton.

This is a finite listener for an externally read and delivered stream
from [the marked source](../latch_edge/README.md).
It does not connect Walker to an autonomous receiver. The proved
guarantee excludes insertions and independent timing errors.
