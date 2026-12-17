# Two writes, a stationary decision and a readable record

On the [eight-tick clock](../../quick/clock/README.md), watch sites
−7, −5, 1 and 3 through 13. A fixed lookup on these fourteen cells
announces a pair of changes. It works on every ready word, even when
the eastern payload is empty. **Every interval of 528 ordinary ticks
contains an announcement.** The lookup requires neither a tick number
nor an observation of any earlier row.

The [announcement theorem](../../../Rule30/LampCrossResult.lean)
and the [snapshot theorem](../../../Rule30/LampCrossSnapshot.lean)
address separate questions. What do the two writes control? How much
of the calculation survives in the growing region to the east?

## Follow one announcement

Use the announcement as tick zero. The lookup supplies a delay
`s` from 1 to 5 and a predicted low alarm `q`.

| Tick | Unedited Rule 30 |
| --- | --- |
| s−1 | Site 6 is zero. |
| s | Site 6 rises to one. Site 7 is one. |
| s+1 | Site 7 falls to zero. |
| 7 | Sites 0 through 2 read `001`. |
| 8 | Both register copies are one. |
| 9 | The NAND instruction starts. |
| 15 | Sites 0 through 2 read `000` for q = 1 and `001` for q = 0. |
| 16 | Sites 1 and 2 both hold the complement of q. |
| 17 or 25 | The next instruction starts at 17 for q = 0 and 25 for q = 1. |

The transition from site 6 to site 7 has a short explanation.
Since site 7 is one, the OR in the rule is one regardless of site
8. The new value of site 7 is therefore the complement of site 6.

For the longer path back to the detector, compare four copies. Flip
site 6 at tick s if `a` is one. Apply the ordinary rule. Flip site 7
on that next row if `b` is one. These are flips of the value present
on the corresponding copy. The first row of this table uses the
original evolution throughout.

| a | b | Site 6 after first choice | Site 7 before second choice | Site 7 after second choice | Low alarm |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 1 | 0 | 0 | q |
| 1 | 0 | 0 | 1 | 1 | 1−q |
| 0 | 1 | 1 | 0 | 1 | 1−q |
| 1 | 1 | 0 | 1 | 0 | q |

The high gate at 7, the high pair at 8 and the instruction at 9
are common to all four copies. Changing either write reverses the
decision at 15 and moves the next instruction by eight ticks.
Changing both cancels at that decision. The
[physical proof](../../../Rule30/LampCrossPath.lean) also puts all
four copies back in the class of clocks with indefinitely many
further opportunities.

The two writes have the same directions on every announced pair.
The surrounding data determine q. The recurrence guarantee applies
to announcements without fixing q in advance.

## Read the past from one row

For recording purposes divide the run into blocks of 560 ticks. In
each block let eight ticks pass, then take the first announcement.
It occurs by tick 528, its site 7 write by 534 and its next instruction
by 553. This convention selects records for inspection. It supplies
nothing to the automaton.

In the following replay the initial payload is empty. At tick 2,240,
a single word of 2,242 bits at sites 1 onward recovers all four
records. The decoder sees that word and the number of blocks to
look back. The seed, earlier observations and dates are withheld.

| Announcement | Site 7 falls | Gate tick | Gate | Next instruction |
| --- | --- | --- | --- | --- |
| 8 | 12 | 23 | 000 | 33 |
| 600 | 606 | 615 | 001 | 617 |
| 1,152 | 1,154 | 1,167 | 000 | 1,177 |
| 1,704 | 1,706 | 1,719 | 000 | 1,729 |

The [decoder](../../../Rule30/LampCrossMemory.lean) recovers all
positive sites of the receiving row and of the alarm row. It also
recovers the starting word of the block. This allows repeated
decoding from a single snapshot, for any number of earlier blocks.

Here is the reason. Pack a positive word x with site 1 in the low
bit. After one tick, the suffix beginning at site 2 is

    E(x) = x XOR ((x >> 1) OR (x >> 2)).

Read the finite word from its rightmost one back toward site 1. Each
old bit is determined by the new bit on its right and two old bits
already recovered. Repeating that [inverse](../../../Rule30/LampCrossUndo.lean)
560 times on sites 561 onward recovers the block input. From that
input the first announcement in the block is determined. The same
inverse on two longer suffixes now recovers the receiving row and
the gate row. This decoder reads a growing spatial interval. The
fourteen-cell detector above observes only current announcements.

## Test the capacity

On separate diagnostic runs, optionally flip just site 7 on the
selected receiving row of each block. Each flip reverses the
corresponding alarm. It can also change the dates of later
announcements. The next selection always uses the current row of
its own copy. There is no restoration of a past state.

All `2^n` switch histories of length n produce distinct final words,
even restricted to sites 33 through `5+560n`. A fresh decoder can
recover the entire switch history in reverse order. No later choices
erase the record of the first difference. The
[separation proof](../../../Rule30/LampCrossArchive.lean) uses the
fact that a rightmost difference travels one site east per tick.
The first differing site 7 write reaches site `567−r` by the end of
its block, where r is the write tick within the block. This puts it
between sites 33 and 557. Every later switch is strictly to its west.

The [single-cell reading](../../../Rule30/LampCrossRead.lean) is
another way to verify this capacity if the starting word of a block
is known. Compare that one moving site against the unedited evolution
of the same starting word. The two values differ exactly when the
switch was used, independently of all later switches.

The diagnostic switches certify dependence and distinguishability.
Only the history with all switches off is claimed as the original
autonomous orbit. The receiver uses a fresh local write each time.
There is no proof that it can fetch arbitrarily old records from
the outgoing region, or that its alarms distinguish halts from loops.

## Verify

```sh
python -m research.general.lamp_cross.lamp_cross --backend python
python -m research.general.lamp_cross.lamp_cross --switches 1011
python -m research.general.lamp_cross.cross_ranks --generate
python -m unittest tests.python.general.test_lamp_cross -v
lake build Rule30.LampCrossSnapshot
```

The replay follows ordinary Rule 30 cones including the left clock.
It checks the reconstructed rows against all their actual positive
sites. The [stationary test](../../../Rule30/LampCrossTurn.lean)
uses two wall cells to recognize the boundary and omits the duplicate
register at site 2. Of 3,072 admissible thirteen-bit prefixes, 648
qualify. The eight [rank trees](../../../Rule30/LampCrossRanks.lean)
contain 10,951 leaves. The [descent proof](../../../Rule30/LampCrossPulse.lean)
bounds the number of consecutive quiet passes by 65, giving
`8 × 66 = 528` ticks including the wait to the next boundary.
