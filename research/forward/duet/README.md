# Two forward observers of Queue

The [original Queue](../../compass_queue/overview/README.md) has an exact observer with
**finite control and two forward views** of the same Rule 30
trajectory. Each view follows two adjacent sites at speed one,
changing direction in response to those cells. At a fixed strobe
it can ask one additional question about the current row. Do all
ones to the right, including the chosen cell, fit in a block of
d+4 sites? Here d is the fixed width of the program header.

The controller needs no growing timer, coordinate table, row
bookmark, queue length or saved tape. It loads the program before
the first strobe. A marked one and the ordinary empty-tape alarm
are both recognized exactly, including after arbitrary writes.

**Two external resources remain.** The views can be arbitrarily far
apart in time. The extra question can inspect an arbitrarily wide
part of a single row. It is a regular test of the right half-row,
with no fixed spatial window. Replacing these resources with a
local halt signal remains open.

[Strict records](../../../Rule30/ForwardTandem.lean) ·
[Moving pairs](../../../Rule30/ForwardDuet.lean) ·
[Two replays](forward_duet.py)

## How a symbol is read

Strobe once every P ticks, where P is the fixed header period
times sixteen. At ordinary tick t, ray r is site t+r. A strobe
row has a one at ray −2. Look left for the next one. A strict
record occurs when that gap first gets longer.

Start both observers at strobe one. To read a symbol, advance to
the next strict record, testing only new rows. Keep the number of
strobes modulo seven.

| First gap modulo 7 | Second gap modulo 7 | Result |
| --- | --- | --- |
| 1 | Skip | Head one |
| 2 | 1 | Head zero |
| 2 | 4 | Empty |

Each nonempty result already places the view at the right
starting point for the surviving word. The first view, called
the rear, repeats this read until empty without appending.
Then the main view starts reading at its original position.
Only the main view can report an alarm.

## Appending one bit

When the main view reads a one, the current slot supplies a word.
For each bit in this word the rear takes three successive strict
records. Through the first record the main view moves at a rate
selected by the bit being written.

| Bit to write | Main moves in each four rear strobes | Following two records |
| --- | --- | --- |
| Zero | Move, move, hold, hold | Hold |
| One | Move, move, move, hold | Hold |

A zero head skips the append. The controller advances the cyclic
slot after each instruction. The same 28-state phase supports
both the four-strobe rhythm and the residue modulo seven. There is
no need to compare the positions of the two observers.

## Why it works

The proof gives the moving row a stream index s. If the largest
power of two dividing s is 2^j, the next strict record takes 2^j
strobes. This is the first later multiple of 2^j, whose quotient
is even.

At step n define U = 8^n. The main view is at the actual launch
plus U strobes. For a one head the first gap is 8U. For a zero
head the two gaps are 2U and 8U. For empty the gaps are 2U and
4U. Since 8 is one modulo seven, this gives the read table.
After deleting a letter U increases by a factor of eight and the
arriving view is again one such unit after the surviving launch.

The empty record after reading the initial word puts the rear at
stream index 8Q, where Q is eight to the power of the total number
of symbols ever installed. From a power of two, strict records
double the index. The next rear gap is 8Q. The selected cadence
advances the main view by 4Q or 6Q, exactly the two possible
Queue digit contributions. Three doublings take the rear to
8 times the new Q. This works for arbitrarily many appended
bits. The proof's U and Q never occur in the controller.

## Locating the records with bounded motion

[ForwardTandem](../../../Rule30/ForwardTandemCursor.lean) keeps a ray
marking each most recent contact. It tests whether the current
row is blank from that ray through ray −3. Each successful test
moves the anchor left to a new one. Both anchors and both
strobe positions progress in only one direction.

[ForwardDuet](../../../Rule30/ForwardDuetMotor.lean) implements these tests
without a ray argument. A pair follows the [approaching
pulse](../pulse/README.md) until its first departure from 01,
then parks on the two right-going rays. The pair moves exactly
one site left or right on every tick of its own time. The
[contact proof](../../../Rule30/ForwardDuetPath.lean) shows that the pair
arrives before the earliest possible strict record. During a
write, a moving follower simply stays on its rays.

The rightmost one is at ray d+1 and the source at ray −2 is
always one at strobes. From the selected ray, the right half-row
therefore has all its ones in d+4 consecutive sites exactly
when there is no extra one before the source. This gives the
[regular test](../../../Rule30/ForwardDuetSuffix.lean) using just the
current view. Neither the location of the source nor the
distance to the contact is supplied.

## Independent replay

```sh
make orbit_fast
python3 -m research forward_tandem --verify
python3 -m research forward_duet --verify
python3 -m research forward_duet --rules '1,' --mark 1 --events 3 --verify
python3 -m unittest discover -s tests -p 'test_forward_duet.py'
```

With rules 1,0 on input 1 the main view reads two ones, then a
zero and finally empty. Both the second one and the zero were
generated during this computation. The two implementations
give the same records and the same observation times.

| Head | Main opens | Main decides | Main after write | Rear after write |
| --- | ---: | ---: | ---: | ---: |
| One | 256 | 2,304 | 14,592 | 129,280 |
| One | 14,592 | 30,976 | 96,512 | 1,046,784 |
| Zero | 96,512 | 260,352 | 260,352 | 1,046,784 |
| Empty | 260,352 | 1,046,784 | 1,046,784 | 1,046,784 |

The moving pairs take 3,888 and 4,236 samples, including the
half-row tests. The native replay checks the sampled intervals
through the blank right exterior and the initial band of each
record on a single ordinary light cone. The final example marks
the generated one even with an empty appendant at its slot.
