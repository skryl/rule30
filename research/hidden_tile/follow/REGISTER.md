# A moving, causally writable register

A value computed near the origin survives indefinitely on a fixed
periodic background. Each scheduled reading uses **one physical cell**.
A separate test confirms that changing just that cell once changes
every later reading. The [ordinary orbit and causal
theorem](../../../Rule30/HiddenFollowPhaseTapOrbit.lean) hold for every
return number, with no simulation horizon.

## The ordinary orbit

Use the [bridge](BRIDGE.md) with its three operands A, B and C.
The west side consists entirely of command one from the
[period-34 construction](PHASE.md). Each 1194-cell command starts
13 clock ticks ahead of the previous command. After 34 such commands
the loading pattern repeats. Thus the left background has period
40,596 and the right background is zero. Both are independent of all
three inputs. The [input proof](../../../Rule30/HiddenFollowPhaseTapInput.lean)
also shows that only sites −1737 through 43 can vary.

| Tick | Physical site | Bit |
| --- | --- | --- |
| 155 | 0 | D = A OR B |
| 375 | 0 | E = D AND C |
| 1909 | −503 | NOT E |
| 3685 | −1115 | NOT E |
| 5461 | −1727 | NOT E |
| 1909 + 1776 n | −503 − 612 n | NOT E |

There are no edits during this computation. The last row applies
to every natural number n. All inputs use the same sampling times
and sites. The register moves 612 sites west per 1776 ticks.

## Why the two branches line up

Ray j means physical site j + t at tick t. A command starts at
some eastern ray and covers 1194 rays to its west. Its outgoing
boundary lies at the western end. A cell 519 rays east of that
boundary holds one if the entering state was low or base, and
zero if the entering state was high. The sampling time depends
on the state phase as follows.

| Entering state | Phase | Ticks to sample | Sample |
| --- | --- | --- | --- |
| Low | 18 | 500 | 1 |
| High | 30 | 488 | 0 |
| Base | 4 | 514 | 1 |

The first pulse from the bridge enters low at tick 1409 or high
at tick 1421. Both branches give the first sample at tick 1909.
The [local proof](../../../Rule30/HiddenFollowPhaseTapCore.lean)
tracks the possible eastern continuations to that sample. It
also proves that replacing the sampled cell with either value
preserves the packet conditions.

| Cell value | Finish current command | Next command | Reach next sample | Total |
| --- | --- | --- | --- | --- |
| 1 | 383 ticks to high | 879 to base | 514 | 1776 |
| 0 | 391 ticks to base | 897 to high | 488 | 1776 |

Two commands span 2388 rays. The physical displacement is
1776 − 2388 = −612. The [return invariant](../../../Rule30/HiddenFollowPhaseTapReturn.lean)
therefore repeats at a common time and place on both branches.

## What the causal test adds

At any return n, assign just that cell to d and resume ordinary
Rule 30. At every return n + m the register now reads d. This
works for either d and all n and m. No command or other cell
needs to be replaced. This is stronger than observing identical
successive reports, since the experiment checks whether the
current bit actually controls the next one.

This is one moving bit. Retention is autonomous. The reassignment
test is an external intervention. We still need a running program
to initiate further writes, and a mechanism that uses growing
storage. The moving bit by itself supplies no stationary halt alarm.

## Replay

```sh
python -m research.hidden_tile.follow.hidden_tile_follow_register 1 0 1
python -m research.hidden_tile.follow.hidden_tile_follow_register 1 0 1 --flip 2 --flip 6
python -m unittest discover -s tests/python/hidden_tile -p 'test_hidden_tile_follow_register.py'
```

The first run reads zeros throughout. The second flips the sampled
bit after return 2 and again after return 6. It reads ones at
returns 3 through 6 and zeros again starting at return 7.
The native runner samples exact light cones. A packed reference
checks shorter examples. The [certificate generator](hidden_tile_follow_tap.py)
reproduces the [Lean tables](../../../Rule30/HiddenFollowPhaseTapCheck.lean).

The [clocked instruction tape](SCRIPT.md) now performs autonomous
hold, write-zero and write-one operations on this register.
