# A generated head and an independently editable retained symbol

A fixed detector at site −3 sees `1001` on consecutive ticks **if and
only if** the cyclic tag computation empties, on eight 11-symbol words
of the program `(0,1,01)`. Three single-cell experiments distinguish
the head, the presence of the next symbol, and their combined result.
The ordinary run needs no intervention. A live tape keeps the detector
quiet forever.

## Installation

Use the [Pending](../ballot_pending/README.md) sender unchanged. Pick
`m ≥ 1`, put `B=533m`, and start from the natural phase-11 Canal field.
Flip B+3, B+4 and B+14. Set B+1, B+2 and B+9 to `!p,q,c`. The proof
allows any eastern tail starting at B+531. Every input uses the same
three data sites. There is no installed truth-table entry per input.

Release uses a different source encoding from Pending. Its logical word
in deletion order is

```
!p !q 0 q c !p q 0 0 !c p
```

`k` numbers completed commands, starting at 0. Command 11 has removed
all original symbols. Let `f=!(p && q)`. At command 19 the generated
tape has head `!f` and carries one extra `1` exactly when `f && c`.
The next rule deletes the head and appends `1` on a high head.

| Input | Tape at 19 | Tape at 20 | First 1001 ending at −3 |
|---|---|---|---|
| 000, 010, 100 | 0 | ε | 1677m+8 |
| 001, 011, 101 | 01 | 1 | never |
| 110, 111 | 1 | 1 | never |

The head signal is generated at B−22, tick 53. At tick 56, B−23 holds
its copy, complemented in the tape reading, and B−11 holds the raw
occupancy of the retained one. B−40 supplies its payload. At tick 64,
the bit at B−14 is zero exactly for the empty result. The detector
requires none of these reading dates. It sees only the continuous
time series at −3.

The first sender pulse occupies B−41 at tick 129 and gives `0x0adb`
on the next sixteen sites, least significant bit first. It travels
41 sites west per 129 ticks. The first `01` at sites 0 and 1 occurs
at `1677m`. The first `1001` at −3 ends eight ticks later. When the
tape survives, the sender enters a forward-invariant lock no later
than tick 560. No later eastern activity can create this alarm.

## Three changes to the evolved row

Each experiment begins with the same initial condition and complements
just the named cell once. All subsequent ticks are ordinary Rule 30.

* **Head, tick 53 at B−22.** This reverses the command-19 head and
  retains the next slot. A singleton switches between empty and live.
  Where the extra symbol is present, the new tape is `11`. Its next
  seven readings are `11,101,010,10,001,01,1`. Thus the intervention
  changes several downstream commands even when the detector stays quiet.
* **Slot, tick 56 at B−11.** On all six words whose command-19 head
  is zero, this toggles `0 ↔ 01`. The head and every earlier tape
  reading agree. The bit at B−14 eight ticks later flips and the distant
  detector changes outcome. For input 001 the new first packet is
  `0x9adb`. It gives exactly `0x0adb` at B−82 on tick 258. The proof
  of this conversion permits every suffix beyond those sixteen bits.
* **Decision, tick 64 at B−14.** This exchanges `ε` and `1` on all
  eight words. On 110 and 111 only, a rescued pulse leaves thirteen
  ticks later. Its first alarm ends at `1677m+21`.

The slot diagnostic is restricted to the six zero-head words. No
other combinations of interventions are assumed.

## Reading convention and limits

The machine uses one common schedule for all displayed commands,
including diagnostics. Up to command 25, fixed windows and Boolean
slot masks on the current row give every tape. There is no logical
queue update in the observer. After command 25 all continuing tapes
have joined the same three-command cycle. At commands 26, 27 and 28
plus 3n, read B−41 and B−42 at ticks 270, 272 and 273 plus 13n.
These two clock cells repeat `11,01,11`. Suppress the first bit if it
is high to read `1,01,1`.

This is a bounded source family. All unmodified halts occur at command
20. The common tail is a clock reading after the data-dependent
transient. Neither the tail nor increasing m supplies arbitrary storage
or an unbounded wait before the decision. The same physical field
also supports the different [Pending](../ballot_pending/README.md)
interpretation, so the alarm statement depends on this explicit
source encoding. It does not establish a general cyclic tag simulation.

## Verification

The Lean namespace is `Canal.Ballot.Release`. `machine` proves the
ordinary tape readings and exact stationary alarm, `trigger` relates
first empty to the raw decision, and `both` identifies the two cells
at tick 56. `headTest`, `switch` and `Slot.toggle` certify the three
interventions. `Slot.normalize` proves the two packet inputs reach
the same westward output. The Python replay separately compares
the displayed commands with cyclic tag execution and checks every
tick through the predicted arrival or quiet test horizon.

```sh
lake build Rule30.CanalBallotReleaseSlotAlarm
python3 -m research canal_ballot_release 001
python3 -m research canal_ballot_release 001 --trial slot
python3 -m research canal_ballot_release 101 --trial head
python3 -m research canal_ballot_release 111 --trial decision
python3 -m unittest discover -s tests -p 'test_canal_ballot_release.py'
```
