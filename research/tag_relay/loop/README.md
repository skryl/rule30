# Reusing both kinds of generated head

One stationary Rule 30 register repeats the cyclic tag computation
below. After a singleton leaves, the next head comes from an
appendant. On two turns the **same rule** sees a freshly written
head. The new 1 admits one digit. The new 0 admits none.

The [experiment](../../../Rule30/TagRelayLoopAlarm.lean) covers **every
repetition**. Intervening on just the new head at either visit
changes the amount written, returns the altered queue to the same
sites, and eventually breaks the heartbeat. Neither comparison
changes any command. All later steps follow ordinary Rule 30.

## Ordinary program and orbit

Start with queue 1 and repeat the seven appendants
**11, 1, ε, 01, 1, 01, ε**. Each turn consumes its head and writes
the indicated appendant only for a 1. Empty stays empty.

| Turn modulo seven | Queue | Appendant | Added | Next queue |
| ---: | --- | --- | --- | --- |
| 0 | 1 | 11 | 11 | 11 |
| 1 | 11 | 1 | 1 | 11 |
| 2 | 11 | ε | ε | 1 |
| 3 | 1 | 01 | 01 | 01 |
| 4 | 01 | 1 | ε | 1 |
| 5 | 1 | 01 | 01 | 01 |
| 6 | 01 | ε | ε | 1 |

Use [Holly](../../hidden_tile/holly_six/README.md) in its original queue
coordinates. At tick 69,537 k read the register at sites 4, 6, 7.
Invert the first digit and trim trailing zeros. The physical bit at
4 therefore equals 0 at turn 1 and 1 at turn 4. These are the
first digits of the pairs just appended at turns 0 and 3. The
[queue proof](../../../Rule30/TagRelayLoopSource.lean) also checks that both
preceding queues contained exactly one digit.

The common initial row has periodic exteriors. Its column at −850
is periodic from tick zero with period 486,759 and neither Holly
alarm occurs. This statement about the column does not assert a
period for the entire row.

## Flip a single generated digit

Let n be any nonnegative integer. At the indicated boundary,
change only site 4. Every earlier row, every other cell, all
supporting fields and the complete western program are unchanged.

| Turn of edit | Edited queue | Next queue | First empty turn |
| --- | --- | --- | --- |
| 7n + 1 | 01 | 1 | 7n + 3 |
| 7n + 4 | 11 | 11 | 7n + 10 |

This is a test of the implementation inside the return loop.
The ordinary 11 and 01 packets differ at sites **4 and 8**.
Changing site 4 alone leaves site 8 inconsistent with the alternate
packet. [Loop.steered](../../../Rule30/TagRelayLoop.lean) checks the two
altered patterns through 25 common commands and recovers the correct
alternate signal. [Loop.repaired](../../../Rule30/TagRelayLoop.lean) proves
the next complete register and western continuation.
[Ready.pop](../../../Rule30/TagRelayLoopRun.lean) reads the new length at
site 6 after one turn. The following turns all lie in the original
packet family.

For every empty turn k after either edit, the fixed spatial word
and the fixed column word begin at tick 69,537 k + 965. There are
no other starts. The ordinary and changed sensor columns differ
exactly at 69,537 k + 1,291 for these k. This includes all windows
overlapping the edit. [Ready.first](../../../Rule30/TagRelayLoopAlarm.lean)
proves the first missing high.

## Replay

```sh
make preload_fast orbit_fast
lake build Rule30.TagRelayLoopAlarm
python3 -m research tag_relay_loop
python3 -m unittest discover -s tests -p test_tag_relay_loop.py -v
```

The [default replay](tag_relay_loop.py) uses the same starting row
for all three runs, checking the full sensor column for 11 turns.
The edit on tick 69,537 gives the first spatial and temporal starts
at tick 209,576 and the first missing high at 209,902. The edit
on tick 278,148 gives the corresponding dates 696,335 and 696,661.
The command compiler never receives the edit or a predicted queue
trajectory. [Tests](../../../tests/python/tag_relay/test_tag_relay_loop.py) also exercise a
nonblank eastern continuation.

The unedited loop continually generates and uses digits. The two
terminating runs are causal comparisons with one deliberate change.
Storage is still the bounded Holly register. There is no claim of
an unbounded FIFO or arbitrary cyclic-tag simulation.
