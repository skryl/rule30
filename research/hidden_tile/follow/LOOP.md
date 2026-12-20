# A fixed cycle of eleven immediate read-after-writes

The [general chain](CHAIN.md) waits for suitable gates. On the active
[relay tape](../relay/README.md) the dates, locations and operand
offsets can all be fixed in advance. Each write finishes at the
**exact cell and tick** used as the next address. Eleven gates take
68 ticks and move ten physical sites west. The cycle repeats forever.

One launch bit at site 89 starts the relay. All other changes encode
the independently installed tape symbols. The following schedule
works for every tape. On passage n add 68n to each tick and subtract
10n from each physical site. Let b and c be tape symbols n and n+1.

| Gate | Tick | Site | Address | Delay | m | First entry | Second entry |
| ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| 0 | 80 | 62 | 1 | 7 | 9 | 3 | ¬1 |
| 1 | 87 | 60 | ¬b | 10 | 7 | 3 | 6 |
| 2 | 97 | 63 | b | 4 | 5 | 6 | 4 |
| 3 | 101 | 62 | 1 | 3 | 6 | 3 | ¬4 |
| 4 | 104 | 59 | 1 | 5 | 8 | ¬6 | 1 |
| 5 | 109 | 56 | 1 | 4 | 5 | 6 | 4 |
| 6 | 113 | 55 | 0 | 5 | 7 | ¬1 | 6 |
| 7 | 118 | 53 | 1 | 10 | 14 | 3 | ¬7 |
| 8 | 128 | 49 | c | 3 | 2 | 3 | ¬1 |
| 9 | 131 | 50 | ¬c | 3 | 1 | 2 | 3 |
| 10 | 134 | 52 | 1 | 14 | 14 | 2 | ¬1 |

At address site P read the old target at P − m. The last two columns
are offsets east of this old target. A ¬ means invert that raw cell.
The new target is the old target XOR the selected entry. Address
zero selects the first and one selects the second. The output appears
after the listed delay at P − m + delay. Gate 10 finishes at site
52 at tick 148, the start of passage 1.

[The gate law](../../../Rule30/HiddenFollowLoop.lean) permits all
16 independent settings of the four current inputs, with the other
cone cells fixed. In the actual trajectory the two entries always
differ. The [field proof](../../../Rule30/HiddenFollowLoopField.lean)
covers every admissible incoming relay prefix. The [clock](../../../Rule30/HiddenFollowLoopClock.lean)
and [composition](../../../Rule30/HiddenFollowLoopCycle.lean) prove
this schedule for every passage, including the return to gate 0.

## Local identification

At any gate on the path, read the 15 cells from P + 4 through P + 18.
This small [lookup table](../../../Rule30/HiddenFollowLoopTag.lean)
identifies the gate. Its cells are disjoint from all four input
locations. [Lean proves](../../../Rule30/HiddenFollowLoopRead.lean)
that the same comparison never matches on any idle mixture of the
period-17 tiles. At gate 7 the existing 1100110 marker is visible
at P + 8. These are observations. Unrelated active wake positions
can also match a tag. The decoder does not drive the automaton.

## Limits

Four addresses per cycle reflect actual tape data. Gates 1 and 8
invert those addresses on the ordinary inputs. Gates 2 and 9 reset
the result to one. The next passage still receives its symbols from
the installed tape. A controller that preserves computed state across
that reset, rewrites fresh tape and signals halt remains open.

## Replay

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_loop 01101
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_loop.py'
```

The replay follows the local tags from tick 80 at site 62. The tests
check 2,816 successive writes with the fast runner and compare
single-cell interventions with each gate's truth table.

A [same-site XNOR and two timing routes](RETURN.md) use the gate-7
contact. Both routes read an arbitrary stream. Their 17-tick offset
lets the control bit participate in all sixteen Boolean functions
at every passage.
