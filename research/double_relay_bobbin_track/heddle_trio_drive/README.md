# Four program bits and a permanent generated write

The four [Priority](../heddle_priority/README.md) sites
300, 429, 565 and 744 are editable independently. Write their initial
values from west to east. Each gives a separate bit of a cyclic tag
program on initial queue `01`. No further edits are needed.

The table has 232 consecutive triples of rules `(01, 1, c1)`. The bit c
is zero except at turns 77, 125, 191 and 231 (zero based). At those
turns c is the complement of the respective input cell. The 696 rules
wrap around. The following five cases exhaust the sixteen tables.

| Input | First write of 11, tick | First regenerated 11 at the head, tick |
|---|---:|---:|
| 0*** | 852 | 858 |
| 10** | 1380 | 1386 |
| 110* | 2106 | 2112 |
| 1110 | 2546 | 2552 |
| 1111 | never | never |

## What the observer reads

On each row let a,b,c,d denote sites 0 through 3 (here c means the
physical cell). Match sites −5 through −1 from left to right.

| Marker | Slot | Tape | Actual write |
|---|---:|---|---|
| 01100 | 0 | cb | ab if c else empty |
| 11010 | 1 | a if b else abc | a |
| 00110 | 2 | b if b else bca | da if b else empty |

No other marker reports. Each head is a literal bit. The full table
cursor is obtained by counting reports modulo 696. The memoryless
reader itself sees only the slot within each triple. It needs neither
the program nor a clock. The report times are exactly 11n, 11n+3 and 11n+5.

At a live programmed turn the incoming datum is at site 8. Five ticks
later its complement at site 3 is the leading symbol of a real write
from the singleton queue `1`. Six more ticks deliver that bit at site 2.
The [contact proof](../../../Rule30/DoubleRelayBobbinTrackHeddlePriorityUse.lean)
also checks both replacements of the input at the live visit.
Once high, the turn begins with `11`, goes through `101` and `011`,
and skips every subsequent third write. Thus some different tables
have identical runs. The register stores one bit, the tape has one to
three symbols, and all these runs are nonhalting.

## Verification

* [Deck](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioDriveDeck.lean) proves
  the three queue transitions for any positive number of triples.
* [Gate](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioDriveGate.lean) and
  [Read](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioDriveRead.lean) connect
  these transitions to literal Rule 30 cells.
* [Load](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioDriveLoad.lean) proves
  the premises on the four-site layout for all turns and arbitrary east
  continuation beyond site 2807.
* [Complete](../../../Rule30/DoubleRelayBobbinTrackHeddleTrioDriveComplete.lean)
  proves initialization, exact reports at all ticks, head identity,
  queue transfer and the generated write at every live programmed rank.

Run `python -m research double_relay_bobbin_track_heddle_trio_drive 1110`.
[Tests](../../../tests/python/double_relay_bobbin_track/test_double_relay_bobbin_track_heddle_trio_drive.py)
compare every tick of two laps per table to independent FIFO updates.
