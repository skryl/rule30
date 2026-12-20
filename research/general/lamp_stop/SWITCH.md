# One generated cell controls a logical letter

On the [Shuttle](SHUTTLE.md) board, a moving cursor clears twice
and takes the phase produced by all previous letters. The next 16
commands transform that phase and write the next cursor. A separate
one-cell comparison shows which part of the computation depends on
the generated value.

The ordinary orbit starts from the usual input and receives no edits.
The eight stationary sites −6 through 1 give the entire alarm. No
display or external computation of a phase is needed to detect it.

## The moving cursor

Number the L letters from 0. The board contains m = 16L + 17 packets
including the header and final polarity swap. For letter i, write
K = 16(i + 1). Its cursor is at

```
t = 216K + 218
j = 1 + 110(m − K − 2) + 116
```

Read the same site j at t − 2, t − 1 and t. It reads `00p`, with p high
if the preceding i letters contain an even number of zeros. At the
next cursor, 3456 ticks later and 1760 sites west, a 1 preserves p and
a 0 toggles p. The first cursor always goes high. The number of such
steps is unbounded across input lengths.

On a copy change only this cursor at t. Resume ordinary Rule 30.
Every later cursor is complemented. The entire stationary train
starting at 216m + 21 and recurring every 17 ticks is exchanged with
permanent silence. [Installed.step and Installed.feedback](../../../Rule30/LampStopShuttleSwitchResult.lean)
include the cleared cells, transfer law, changed cell, all later
cursors and all-time alarm comparison.

## A precise letter substitution

Changing the cursor always reverses the verdict. To change the
**whole epoch-three display** to the one for the opposite input
letter, use this slightly more specific experiment on a separate copy.
Select a command offset k within the letter using the cursor p and the
letter b under test.

| p | b | k | Pair | Physical tick | Site |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 14 | 10 | t + 3024 | j − 1540 |
| 0 | 1 | 0 | 00 | t | j |
| 1 | 0 | 0 | 00 | t | j |
| 1 | 1 | 8 | 00 | t + 1728 | j − 880 |

The selected site reads `00` then the complement of b. Flip that
one bit on the third tick. There are no other changes. The pair of
32-cell output slots, after removing blank slots and concatenating,
now produces exactly the output for the opposite letter. A payload
can move between those slots. The following register is correct for
the replacement and every unread packet is valid. The whole streamed
epoch-three tape, phase and all-time stationary decision now match
the cyclic tag system with just letter i toggled. Earlier epochs have
already been observed and remain unchanged.

- [Primer and 17-bit extension](../../../Rule30/LampStopShuttleSwitchReady.lean)
  verifies both command pairs against arbitrary eastern continuations.
- [Live.dispatch](../../../Rule30/LampStopShuttleSwitchRun.lean) restores
  the exact register and the unread command stream.
- [Live.output](../../../Rule30/LampStopShuttleSwitchPair.lean) checks
  both output slots and silence through the letter.
- [Installed.substitute](../../../Rule30/LampStopShuttleSwitchSource.lean)
  covers arbitrary prefixes, suffixes and the final letter. It applies
  also to Sail via `Switch.sail` with m set to its padded packet count.
  The epoch-three comparison here uses the streamed projection.

## Replay

```sh
python -m research.general.lamp_stop.switch 01011 1
python -m research.general.lamp_stop.switch 01011 2
python -m unittest discover -s tests/python/general -p test_lamp_stop_switch.py
```

The first example changes a low cell at tick 7130, site 7047.
The streamed tape contracts from 160 to 128 bits and its phase
changes from 4 to 0. The later cursors change from `011` to `100`.
The first three hits are 20973, 20990 and 21007.

The second example uses the latest of the three substitution sites,
at tick 13610 and site 3747. The tape length stays 160 and the phase
again changes from 4 to 0. The packed replay samples every stationary
detector tick through the requested periods. Lean proves both
directions for all time.

These are causal checks of a physical register on a restricted
source. The ordinary orbit carries its own phase from letter to
letter. A general cyclic tag simulation still needs a mechanism
for appending output to an unbounded queue and consuming that
output in future passes. This construction consumes a finite
initial command stream.
