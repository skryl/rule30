# One moving strip clocks eight generated Queue words

A **single Rule 30 orbit** contains all eight [Dial Tri](../tri/README.md)
paths. A 71-cell window moves one site to the right per tick. At **every
ordinary tick** a fixed test of 68 cells in the window decides whether
to read the other three. No clock phase, launch time, path label or
counter is supplied to this test. Its first recognition of each path is
exactly the live launch at command 8. The three reserved sites there
are the actual generated Queue symbols. Their majority reports exactly
the four words for which this cyclic program eventually empties.

**The eight paths share the orbit.** In particular a nonhalting path
sees the positive outputs of the other paths between its own commands.
This is a synchronized readout for eight simultaneous paths. Selecting
one intended execution and silencing all the others is still open.

## What is checked

Start with the 010 board of Dial Tri and advance 45,518,112 ticks.
All eight paths use strobe period 112 and the same moving program
header. Their starts differ by at most 16,352 physical ticks. The
source program and data are given in [Dial Tri](../tri/README.md).
The phase offsets come from the initial Binary ages alone.

| abc | Start | First label | Automatic output |
| --- | ---: | ---: | --- |
| 110 | 14,336 | 38,424,400 | High |
| 111 | 14,560 | 38,481,744 | High |
| 100 | 16,128 | 40,259,408 | Low |
| 101 | 16,352 | 40,316,752 | High |
| 010 | 0 | 53,104,464 | Low |
| 011 | 224 | 53,161,808 | High |
| 000 | 1,792 | 54,939,472 | Low |
| 001 | 2,016 | 54,996,816 | Low |

These eight ticks plus **all nonnegative multiples of 67,108,864**
are the complete set of recognition times. The detector has no deadline.
For every live command of a path, including the four infinite executions,
the high test at that command is equivalent to being at command 8 of a
path that eventually empties. This statement is weaker than an exact
halt signal for an individual run. For example the 010 path starts at
zero and runs forever, and the first high at 38,424,400 is a genuine
110 vote between its commands. The stationary three-sample receiver
on this shared board stays silent forever.

## Fixed observation

Let d = 4,187,461,815 be the anchor station. At tick t the leftmost
site of the window is d + 11 − 53,104,464 + t. The initial word at
this site is `0x6be71ec8a7751764b8` in increasing order from the low bit,
with a zero exterior to the right. The exact moving update of the entire
suffix is `z ^= (z >> 1) | (z >> 2)`.

The guard matches any of eight fixed templates with offsets **13, 19
and 30 ignored**. At a match, these three sites hold !a, !b and c,
respectively. The detector reads their values directly. They are the
physical Queue taps of ranks 17, 14 and 9. In a diagnostic copy,
rewriting any subset of the three inputs leaves the clock pulse
unchanged and gives the corresponding new majority result.

A 58-site version already recognizes the right command among all
live launches. Its ordinary-tick schedule repeats too soon, once
per 4,194,304 ticks. The next 13 cells separate these sixteen copies.
The [implementation](queue_dial_tall.py) lists the eight literal
templates. No source simulation or table of dates is needed by the
moving test.

## Proof and replay

* [Common orbit](../../../Rule30/QueueDialCommon.lean),
  [film](../../../Rule30/QueueDialCommonFilm.lean),
  [initial strip](../../../Rule30/QueueDialCommonGrid.lean),
  [short guard](../../../Rule30/QueueDialCommonGuard.lean),
  [command invariant](../../../Rule30/QueueDialCommonPaths.lean).
* [Four clock digits](../../../Rule30/QueueDialCommonEpoch.lean) also separate
  the copies if the input bits participate in qualification.
* [Compressed columns](../../../Rule30/QueueDialRoll.lean) and
  [verification](../../../Rule30/QueueDialRollSound.lean) allow a different
  period at each depth. The kernel checks each initial bit and every
  cyclic Rule 30 equation, including the wrap.
* [Long film](../../../Rule30/QueueDialTallFilm.lean),
  [clock](../../../Rule30/QueueDialTallClock.lean),
  [independent guard](../../../Rule30/QueueDialTallGuard.lean),
  [outputs and overlap](../../../Rule30/QueueDialTallResult.lean).

```sh
lake build Rule30.QueueDialTallResult
python3 -m research queue_dial_tall --full
python3 -m unittest discover -s tests -p 'test_queue_dial_tall.py'
```

The independent packed replay checks all 67,108,864 ticks of the
71-site period. The native full-row runner checks its initial portion.
The Lean proof covers the whole future and the earlier source alignment.
